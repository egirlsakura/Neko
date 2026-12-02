import os
import re
import json
import time
import base64
import sqlite3
import html as html_module
import asyncio
import random
import logging
import unicodedata
import shutil
import tempfile
import importlib.metadata
from array import array
from collections import deque
from urllib.parse import quote, urlsplit, parse_qs, urljoin

import aiohttp
import discord
from discord import app_commands
from discord.ext import commands
from discord.voice_state import VoiceConnectionState
import yt_dlp
from dotenv import load_dotenv

try:
    from ytmusicapi import YTMusic
except ImportError:
    YTMusic = None

try:
    # Já vem instalado junto com o yt-dlp; usado só para ler a duração.
    from mutagen import File as MutagenFile
except ImportError:
    MutagenFile = None

try:
    import wavelink
except ImportError:
    wavelink = None

load_dotenv()

TOKEN = os.getenv("DISCORD_TOKEN")
YOUTUBE_AUDIO_ENABLED = os.getenv("YOUTUBE_AUDIO_ENABLED", "false").lower() in ("1", "true", "yes")
# Experimental, separate voice transport. Never use personal Google credentials.
LAVALINK_ENABLED = os.getenv("LAVALINK_ENABLED", "false").lower() in ("1", "true", "yes")
LAVALINK_HOST = os.getenv("LAVALINK_HOST", "").strip()
LAVALINK_PORT = os.getenv("LAVALINK_PORT", "2333").strip()
LAVALINK_PASSWORD = os.getenv("LAVALINK_PASSWORD", "")
LAVALINK_TLS = os.getenv("LAVALINK_TLS", "false").lower() in ("1", "true", "yes")
LAVALINK_AUTO = os.getenv("LAVALINK_AUTO", "true").lower() in ("1", "true", "yes")
LAVALINK_NODE_ID = "neko-private"
_lavalink_connect_lock = asyncio.Lock()
_lavalink_sessions = {}
MAX_QUEUE = 100             # máximo de faixas na fila
MAX_PLAYLIST_TRACKS = 100   # máximo carregado de uma playlist por link
MAX_SAVED_TRACKS = 200      # máximo de faixas em uma playlist salva
MAX_BLOCKS = 10             # máximo de playlists no rodízio
MAX_CONSECUTIVE_FAILURES = 10  # para de tentar após tantas falhas seguidas
SOUNDCLOUD_TRIES = 24       # candidatos por consulta; extração limitada e sem duplicatas

# Banco das playlists criadas pelo bot (SQLite, arquivo local).
DB_PATH = os.getenv("PLAYLIST_DB", "playlists.db")

# Pasta dos arquivos de música (enviados com /musica_adicionar).
# Por padrão usa /data/musicas quando a pasta /data existe (costuma
# ser persistente em hospedagens); senão, "musicas" ao lado do bot.py.
MUSIC_DIR = os.getenv("MUSIC_DIR") or (
    "/data/musicas"
    if os.path.isdir("/data") and os.access("/data", os.W_OK)
    else "musicas"
)
AUDIO_EXTS = (".mp3", ".ogg", ".wav", ".flac", ".m4a", ".opus", ".aac")
MAX_AUDIO_BYTES = 100 * 1024 * 1024  # 100 MB por arquivo

# API oficial do Spotify: metadados de faixas e álbuns, nunca áudio.
SPOTIFY_CLIENT_ID = os.getenv("SPOTIFY_CLIENT_ID")
SPOTIFY_CLIENT_SECRET = os.getenv("SPOTIFY_CLIENT_SECRET")

# Nome antigo do arquivo de cookies, apenas para diagnóstico; nunca carregado.
COOKIES_FILE = os.getenv("YTDLP_COOKIES", "cookies.txt")

logging.basicConfig(level=logging.INFO)
log = logging.getLogger("Neko")

try:
    os.makedirs(MUSIC_DIR, exist_ok=True)
    log.info("Pasta de músicas: %s", MUSIC_DIR)
except OSError:
    log.warning("Não consegui criar a pasta de músicas: %s", MUSIC_DIR)

intents = discord.Intents.default()
bot = commands.Bot(command_prefix="!", intents=intents)

YDL_OPTIONS = {
    "format": "bestaudio/best",
    "noplaylist": True,
    "quiet": True,
    "no_warnings": False,
    "default_search": "ytsearch",
    "socket_timeout": 15,
    "retries": 3,
}

# EJS: Deno é preferido; Node e QuickJS são alternativas instaladas pelo host.
JS_RUNTIMES = {}
for runtime, executable in (("deno", "deno"), ("node", "node"), ("quickjs", "qjs")):
    runtime_path = shutil.which(executable)
    if runtime_path:
        JS_RUNTIMES[runtime] = {"path": runtime_path}
if JS_RUNTIMES:
    YDL_OPTIONS["js_runtimes"] = JS_RUNTIMES
    log.info("Runtimes JavaScript encontrados: %s", ", ".join(JS_RUNTIMES))
else:
    log.warning("Nenhum runtime JavaScript encontrado. Instale Deno ou Node compatível.")
log.info("FFmpeg: %s", shutil.which("ffmpeg") or "não encontrado")

# Nesta revisão, yt-dlp não recebe cookies nem proxy de configuração.
# O Lavalink usa somente o nó privado configurado pelo administrador.

FFMPEG_OPTIONS = {
    "before_options": (
        "-reconnect 1 -reconnect_streamed 1 "
        "-reconnect_delay_max 5"
    ),
    "options": "-vn",
}

# Arquivos locais não usam as opções de reconexão de rede.
FFMPEG_LOCAL_OPTIONS = {"options": "-vn"}

# Opus direto evita o encoder PCM do discord.py. PCM continua disponível.
AUDIO_MODE = os.getenv("AUDIO_MODE", "opus").strip().lower()
if AUDIO_MODE not in ("opus", "pcm"):
    AUDIO_MODE = "opus"


def package_version(name):
    try:
        return importlib.metadata.version(name)
    except importlib.metadata.PackageNotFoundError:
        return "não instalado"


class NekoVoiceState(VoiceConnectionState):
    """Diagnóstico do envio UDP; mantém a criptografia original do discord.py."""
    def __init__(self, voice_client):
        super().__init__(voice_client)
        self.neko_sent = 0
        self.neko_failed = 0
        self.neko_bytes = 0

    def send_packet(self, packet):
        try:
            super().send_packet(packet)
        except OSError as error:
            self.neko_failed += 1
            if self.neko_failed == 1 or self.neko_failed % 250 == 0:
                log.warning("UDP falhou: porta=%s errno=%s falhas=%d",
                            self.voice_port, error.errno, self.neko_failed)
            raise
        self.neko_sent += 1
        self.neko_bytes += len(packet)
        if self.neko_sent == 1 or self.neko_sent % 250 == 0:
            log.info("UDP enviado ao socket: porta=%s pacotes=%d bytes=%d falhas=%d DAVE=%s pronto=%s",
                     self.voice_port, self.neko_sent, self.neko_bytes, self.neko_failed,
                     self.dave_protocol_version, self.can_encrypt)


class NekoVoiceClient(discord.VoiceClient):
    def create_connection_state(self):
        return NekoVoiceState(self)


def voice_snapshot(voice):
    state = voice._connection
    return (getattr(state, "neko_sent", 0), getattr(state, "neko_failed", 0))


def log_voice_state(voice, label):
    state = voice._connection
    member = voice.guild.me
    vs = member.voice if member else None
    perms = voice.channel.permissions_for(member) if member else None
    log.info("Voz %s: UDP_destino=%s DAVE_versao=%s DAVE_pronto=%s transporte=%s "
             "falar=%s mute=%s self_mute=%s suppress=%s opus=%s",
             label, getattr(state, "voice_port", None),
             getattr(state, "dave_protocol_version", None), getattr(state, "can_encrypt", None),
             voice.mode, getattr(perms, "speak", None), getattr(vs, "mute", None),
             getattr(vs, "self_mute", None), getattr(vs, "suppress", None), discord.opus.is_loaded())


async def voice_ready(voice):
    """Aguarda a sessão DAVE negociada, sem desativar criptografia."""
    deadline = asyncio.get_running_loop().time() + 10
    while voice.is_connected():
        state = voice._connection
        if not state.dave_protocol_version or state.can_encrypt:
            log_voice_state(voice, "pronta")
            return True
        if asyncio.get_running_loop().time() >= deadline:
            break
        await asyncio.sleep(0.2)
    log_voice_state(voice, "não pronta")
    return False


class DiagnosticAudio(discord.AudioSource):
    """Conta frames lidos pelo player e registra o stderr do FFmpeg."""
    def __init__(self, source, stderr_file, mode, label):
        self.original = source
        self.stderr_file = stderr_file
        self.mode = mode
        self.label = label
        self.frames = 0
        self.bytes_read = 0
        self.peak = 0
        self.closed = False

    def is_opus(self):
        return self.original.is_opus()

    def read(self):
        data = self.original.read()
        if data:
            self.frames += 1
            self.bytes_read += len(data)
            if not self.is_opus() and (self.frames == 1 or self.frames % 25 == 0):
                samples = array("h", data)
                self.peak = max(self.peak, max(map(abs, samples), default=0))
            if self.frames == 1 or self.frames % 250 == 0:
                log.info("Áudio %s [%s]: frames=%d bytes=%d pico_PCM=%s",
                         self.label, self.mode, self.frames, self.bytes_read,
                         self.peak if not self.is_opus() else "n/a")
        return data

    @property
    def volume(self):
        return getattr(self.original, "volume", None)

    @volume.setter
    def volume(self, value):
        if not self.is_opus():
            self.original.volume = value

    def cleanup(self):
        if self.closed:
            return
        self.closed = True
        try:
            self.original.cleanup()
        finally:
            try:
                self.stderr_file.seek(0, os.SEEK_END)
                size = self.stderr_file.tell()
                self.stderr_file.seek(max(0, size - 8000))
                details = self.stderr_file.read().decode("utf-8", errors="replace")
                # URLs assinadas e parâmetros de autenticação não devem ir aos logs.
                details = re.sub(r"https?://[^\s]+", "[URL omitida]", details)
                if details.strip():
                    log.warning("FFmpeg [%s/%s]: %s", self.label, self.mode, details.strip())
                log.info("Fim áudio %s [%s]: frames=%d bytes=%d pico_PCM=%s",
                         self.label, self.mode, self.frames, self.bytes_read,
                         self.peak if not self.is_opus() else "n/a")
            finally:
                self.stderr_file.close()


def create_audio_source(input_value, mode, volume, label, *, local=False, tone=False):
    opts = dict(FFMPEG_LOCAL_OPTIONS if local else FFMPEG_OPTIONS)
    if tone:
        opts = {"before_options": "-f lavfi", "options": "-vn -t 5"}
    opts["before_options"] = ("-nostdin -hide_banner -loglevel warning " + opts.get("before_options", "")).strip()
    stderr_file = tempfile.TemporaryFile(mode="w+b")
    try:
        if mode == "opus":
            opts["options"] += f" -af volume={max(0.0, min(1.0, volume)):.3f}"
            original = discord.FFmpegOpusAudio(input_value, codec=None, bitrate=128, stderr=stderr_file, **opts)
        else:
            original = discord.PCMVolumeTransformer(
                discord.FFmpegPCMAudio(input_value, stderr=stderr_file, **opts),
                volume=volume,
            )
        return DiagnosticAudio(original, stderr_file, mode, label)
    except BaseException:
        stderr_file.close()
        raise


# Imagens aceitas nos comandos de avatar e banner.
IMAGE_TYPES = {"image/png", "image/jpeg", "image/gif", "image/webp"}
MAX_IMAGE_BYTES = 10 * 1024 * 1024  # 10 MB


class Track:
    """Uma faixa da fila.

    Se `url` (stream) ainda não existe, a faixa é "preguiçosa":
    o áudio só é buscado na hora de tocar (ensure_stream). Isso
    permite carregar playlists grandes sem esperar cada música.
    """

    def __init__(self, data, requester):
        self.title = data.get("title") or "Faixa desconhecida"
        self.url = (
            data.get("webpage_url")
            or data.get("original_url")
            or ""
        )
        self.stream = data.get("url")
        # Link ou texto usado para (re)buscar a faixa depois.
        self.query = data.get("query") or self.url or self.title
        self.duration = data.get("duration") or 0
        self.artist = (
            data.get("artist")
            or data.get("uploader")
            or "Artista desconhecido"
        )
        self.thumbnail = data.get("thumbnail")
        self.license_url = data.get("license_url")
        self.requester = requester
        # Preenchido quando a faixa vem do rodízio de playlists.
        self.block_id = data.get("block_id")
        # True quando é um arquivo da pasta de músicas.
        self.local = bool(data.get("local"))
        self.source_name = data.get("source_name") or data.get("extractor_key") or ("Arquivo local" if self.local else "")

    async def ensure_stream(self):
        if self.stream:
            return

        resolved = await resolve_track(self.query, self.requester)
        self.stream = resolved.stream
        self.title = resolved.title
        self.url = resolved.url
        self.duration = resolved.duration
        self.artist = resolved.artist
        self.thumbnail = resolved.thumbnail
        self.license_url = resolved.license_url
        self.local = resolved.local
        self.source_name = resolved.source_name


class PlaylistBlock:
    """Uma playlist do rodízio (adicionada com /playduspika)."""

    def __init__(self, block_id, link, title, requester, items):
        self.id = block_id
        self.link = link
        self.title = title or "Playlist"
        self.requester = requester
        # Lista de dicts: title, query, uploader, duration.
        self.items = items


class MusicPlayer:
    def __init__(self):
        self.queue = deque()
        self.current = None
        self.voice = None
        self.channel = None
        self.panel = None
        self.volume = 0.5
        self.audio_mode = AUDIO_MODE
        self.loop = False
        self.shuffle = False
        self.autoplay = False
        self.lock = asyncio.Lock()

        # Rodízio de playlists (separado da fila normal).
        self.blocks = []
        self.block_index = 0
        self.block_pos = 0
        self.block_counter = 0
        self.rotation_loop = True


players = {}


def get_player(guild_id):
    if guild_id not in players:
        players[guild_id] = MusicPlayer()
    return players[guild_id]


def format_time(seconds):
    seconds = int(seconds or 0)
    minutes, secs = divmod(seconds, 60)
    hours, minutes = divmod(minutes, 60)

    if hours:
        return f"{hours}:{minutes:02}:{secs:02}"
    return f"{minutes}:{secs:02}"


# ---------------------------------------------------------------
# Arquivos de música locais
# ---------------------------------------------------------------

def list_local_files():
    """Nomes dos arquivos de áudio da pasta de músicas."""
    if not os.path.isdir(MUSIC_DIR):
        return []

    return sorted(
        name
        for name in os.listdir(MUSIC_DIR)
        if name.lower().endswith(AUDIO_EXTS)
        and len(name) <= 100
        and os.path.isfile(os.path.join(MUSIC_DIR, name))
    )


def safe_music_path(name):
    """Caminho seguro de um arquivo da pasta de músicas."""
    base = os.path.realpath(MUSIC_DIR)
    path = os.path.realpath(os.path.join(base, os.path.basename(name)))

    if (
        not path.startswith(base + os.sep)
        or not path.lower().endswith(AUDIO_EXTS)
        or not os.path.isfile(path)
    ):
        raise ValueError("Arquivo não encontrado na pasta de músicas.")

    return path


def safe_filename(filename):
    """Nome de arquivo limpo, sem pastas nem símbolos estranhos."""
    stem, ext = os.path.splitext(os.path.basename(filename))
    stem = re.sub(r"[^\w\s().,'&+-]", "_", stem).strip()[:80] or "musica"
    return stem + ext.lower()


def local_duration(path):
    """Duração do arquivo em segundos (0 se não conseguir ler)."""
    if MutagenFile is None:
        return 0

    try:
        audio = MutagenFile(path)
        return int(audio.info.length) if audio and audio.info else 0
    except Exception:
        return 0


def local_track(name, requester):
    path = safe_music_path(name)
    filename = os.path.basename(path)

    return Track(
        {
            "title": os.path.splitext(filename)[0],
            "url": path,
            "query": f"local:{filename}",
            "uploader": "Arquivo local",
            "duration": local_duration(path),
            "local": True,
        },
        requester,
    )


# Testa se o mesmo FFmpeg da reprodução consegue decodificar áudio.
# Desative apenas se a hospedagem tiver limitação de processos/latência.
AUDIO_PREFLIGHT = os.getenv("AUDIO_PREFLIGHT", "true").lower() not in ("0", "false", "no")


async def verify_playable_audio(url):
    if not AUDIO_PREFLIGHT or not shutil.which("ffmpeg"):
        return
    if not isinstance(url, str) or not url.startswith(("https://", "http://")):
        raise ValueError("URL de áudio não suportada")
    process = await asyncio.create_subprocess_exec(
        "ffmpeg", "-nostdin", "-v", "error", "-i", url,
        "-map", "0:a:0", "-t", "0.5", "-ac", "1", "-ar", "8000",
        "-f", "s16le", "pipe:1",
        stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.DEVNULL,
    )
    try:
        audio, _ = await asyncio.wait_for(process.communicate(), timeout=12)
    except (asyncio.TimeoutError, asyncio.CancelledError):
        if process.returncode is None:
            try:
                process.kill()
            except ProcessLookupError:
                pass
        await process.wait()
        raise
    if process.returncode != 0 or not audio:
        raise ValueError("FFmpeg não conseguiu decodificar o áudio da fonte")


async def extract_info(query, *, preflight=True):
    loop = asyncio.get_running_loop()

    def extract():
        with yt_dlp.YoutubeDL({**YDL_OPTIONS, **({"socket_timeout": 7, "retries": 0, "extractor_retries": 0} if not preflight else {})}) as ydl:
            info = ydl.extract_info(query, download=False)

            if info and "entries" in info:
                info = next(
                    (item for item in info["entries"] if item),
                    None,
                )

            if not info or not info.get("url"):
                raise ValueError("Nenhum áudio reproduzível encontrado.")

            return info

    info = await loop.run_in_executor(None, extract)
    if preflight:
        await verify_playable_audio(info["url"])
    return info


async def extract_flat_entries(query, limit):
    """Lista os resultados de uma busca sem abrir cada um."""
    loop = asyncio.get_running_loop()

    def extract():
        options = {
            **YDL_OPTIONS,
            "extract_flat": True,
            "playlistend": limit,
            **({"socket_timeout": 7, "retries": 0, "extractor_retries": 0} if query.startswith("scsearch") else {}),
        }
        with yt_dlp.YoutubeDL(options) as ydl:
            info = ydl.extract_info(query, download=False)
        return [
            entry
            for entry in (info or {}).get("entries") or []
            if entry
        ]

    return await loop.run_in_executor(None, extract)


VARIANT_PATTERNS = {
    "remix": r"\b(?:remix(?:ed|es)?|bootleg|mash[ -]?up|rework|edit)\b",
    "cover": r"\b(?:cover(?:s|ed)?|karaoke|tribute|fan[ -]?made)\b|歌ってみた|カバー",
    "speed": r"\b(?:sped[ -]?up|slowed|nightcore|daycore|speed[ -]?up|8d)\b",
    "instrumental": r"\b(?:instrumental|acoustic|piano version|orchestral|backing track)\b|インスト",
    "live": r"\b(?:live|concert|ao vivo|en vivo|unplugged)\b|ライブ",
    "reverb": r"\b(?:reverb|bass boosted)\b",
}


def match_words(value):
    value = unicodedata.normalize("NFKD", str(value or "").casefold())
    value = "".join(c for c in value if not unicodedata.combining(c))
    return {w for w in re.findall(r"[^\W_]+", value) if w not in NOISE_WORDS and w not in {"the", "by", "and"}}


def music_label(value):
    value = unicodedata.normalize("NFKC", str(value or "").casefold())
    # Strip Latin accents, never dakuten or other non-Latin marks.
    out, latin = [], False
    for c in unicodedata.normalize("NFD", value):
        if unicodedata.combining(c):
            if not latin:
                out.append(c)
        else:
            latin = "LATIN" in unicodedata.name(c, "")
            out.append(c)
    return " ".join(re.findall(r"[^\W_]+", unicodedata.normalize("NFC", "".join(out))))


# Explicit artist-scoped aliases; no automatic guesses of kanji readings.
TITLE_ALIASES = {
    "aimer": [("Zankyosanka", "残響散歌", "Zankyou Sanka", "Zankyō Sanka", "Zankyo Sanka")],
    "lisa": [("Gurenge", "紅蓮華")],
    "yonige": [("悲しみはいつもの中", "Kanashimi wa Itsumo no Naka", "Kanashimiha Itsumo no Naka", "kanashimihaitsumononaka")],
}


def known_title_aliases(artist, title):
    for group in TITLE_ALIASES.get(music_label(artist), ()):
        if music_label(title) in {music_label(v) for v in group}:
            return list(group)
    return []


def artist_labels(info):
    # Prefer declared performers; uploader/channel is only a conservative fallback.
    names = []
    for key in ("artists", "artist", "track_artist", "creator"):
        value = info.get(key)
        if isinstance(value, (list, tuple)):
            names.extend(x.get("name", "") if isinstance(x, dict) else str(x) for x in value)
        elif isinstance(value, str) and value.strip():
            names.append(value)
    if not names:
        names = [info.get("uploader") or info.get("channel") or ""]
    labels = set()
    for name in names:
        label = music_label(name)
        label = re.sub(r"(?:\s+)(?:official|oficial|topic|vevo|official channel)$", "", label)
        if label:
            labels.add(label)
    return labels


class MusicExpectation:
    def __init__(self, request, artist, title, aliases=()):
        self.request = request
        self.artist = artist
        self.title = title
        self.isrcs = set()
        self.titles = set()
        self.aliases = []
        self.catalog_links = []
        self.spotify_exact = False
        self.spotify_id = None
        self.spotify_artists = set()
        self.duration_ms = None
        self.seen_soundcloud = set()
        self.add_aliases(*known_title_aliases(artist, title), title, *aliases)

    def add_aliases(self, *values):
        for value in values:
            if not isinstance(value, str) or not value.strip() or len(value) > 200:
                continue
            label = music_label(value)
            if label and label not in self.titles:
                self.titles.add(label)
                self.aliases.append(value.strip())

    def queries(self):
        # Prefer canonical catalog spelling, then native title and other aliases.
        return list(dict.fromkeys(f"{self.artist} {v}" for v in self.aliases))[:5]


def explicit_expectations(request):
    """Accept artist/title in either order without relaxing identity checks."""
    parts = re.split(r"\s+(?:-|–|—)\s+", request, maxsplit=1)
    if len(parts) != 2 or not all(part.strip() for part in parts):
        # A plain query is enough when it exactly matches a known artist/title
        # alias in either order. Never guess the artist from a single word.
        q = music_label(request)
        matches = []
        for artist, groups in TITLE_ALIASES.items():
            for group in groups:
                for title in group:
                    a, t = music_label(artist), music_label(title)
                    if q in {f"{a} {t}", f"{t} {a}"}:
                        matches.append(MusicExpectation(request, artist, title, group))
                        break
        return matches if len(matches) == 1 else []
    left, right = (part.strip() for part in parts)
    forward = MusicExpectation(request, left, right)
    reverse = MusicExpectation(request, right, left)
    # Known, artist-scoped aliases resolve orientation before making network calls.
    f_known = bool(known_title_aliases(left, right))
    r_known = bool(known_title_aliases(right, left))
    if f_known != r_known:
        return [forward if f_known else reverse]
    if music_label(left) == music_label(right):
        return [forward]
    return [forward, reverse]


def explicit_expectation(request):
    options = explicit_expectations(request)
    return options[0] if options else None


def requested_title_alias(request, artist):
    # Remove the performer only when the request actually contains that exact name.
    q, a = music_label(request), music_label(artist)
    if a and q.startswith(a + " "):
        return q[len(a) + 1:]
    if a and q.endswith(" " + a):
        return q[:-len(a) - 1]
    return q if q and a and not re.search(r"(?:^| )" + re.escape(a) + r"(?: |$)", q) else ""


def catalog_query_match(text, info):
    q = music_label(text)
    title = str(info.get('title') or '')
    for artist in artist_labels(info):
        for alias in [title, *known_title_aliases(artist, title), *info.get('aliases', [])]:
            t = music_label(alias)
            if not t or not artist:
                continue
            if q in {t, f'{artist} {t}', f'{t} {artist}'}:
                identity = MusicExpectation(text, artist, title, (alias,))
                if acceptable_music_result(identity, info):
                    return True
    return False


def title_labels(info, artist):
    raw = str(info.get("track") or info.get("title") or "")
    # Remove only known presentation labels, not arbitrary brackets (may name a cover artist).
    raw = re.sub(r"[\(\[【]\s*(?:official (?:music )?video|official audio|lyrics?|clipe oficial|mv|hd|4k)\s*[\)\]】]", " ", raw, flags=re.I)
    label = music_label(raw)
    a = music_label(artist)
    labels = {label}
    if a and label.startswith(a + " "):
        labels.add(label[len(a) + 1:])
    if a and label.endswith(" " + a):
        labels.add(label[:-len(a) - 1])
    return labels


def acceptable_music_result(request, info):
    """Exact performer and recording metadata for automatic playback; not audio fingerprinting."""
    title = str(info.get("title") or "")
    if not title:
        return False
    query = request.request if isinstance(request, MusicExpectation) else request
    for pattern in VARIANT_PATTERNS.values():
        if re.search(pattern, title, re.I) and not re.search(pattern, query, re.I):
            return False
    if isinstance(request, MusicExpectation):
        codes = recording_isrcs(info)
        if request.isrcs and codes and request.isrcs.isdisjoint(codes):
            return False
        if music_label(request.artist) not in artist_labels(info):
            return False
        # Reject a leading performer credit when it is not the expected performer.
        lead = re.match(r"^\s*[【\[]([^】\]]+)[】\]]", title)
        if lead and music_label(lead.group(1)) not in {music_label(request.artist), *request.titles}:
            return False
        return bool(request.titles & title_labels(info, request.artist)) or bool(request.isrcs & codes)
    # Only used to discover metadata references, never to authorize playback.
    # A reference must match the requested performer separately, or be a title-only
    # exact match. Do not treat another singer credited in the title as the artist.
    q = music_label(query)
    if q == music_label(title):
        return True
    for artist in artist_labels(info):
        alias = requested_title_alias(query, artist)
        if alias and alias != q and match_words(alias) and match_words(alias) <= match_words(title):
            return True
    return False


def spotify_match_reason(expected, info):
    """Return the strength of the match, or a specific rejection reason."""
    codes = recording_isrcs(info)
    if expected.isrcs and codes and not (expected.isrcs & codes):
        return False, 'ISRC divergente'
    if artist_labels(info) != expected.spotify_artists:
        return False, 'intérprete divergente'
    if not (expected.titles & title_labels(info, expected.artist)):
        return False, 'título divergente'
    try:
        duration_ms = float(info.get('duration') or 0) * 1000
    except (ValueError, TypeError, OverflowError):
        return False, 'duração inválida'
    if not expected.duration_ms or not (duration_ms > 0):
        return False, 'duração ausente'
    if abs(duration_ms - expected.duration_ms) > 3000:
        return False, f'duração divergente ({duration_ms/1000:.1f}s versus {expected.duration_ms/1000:.1f}s)'
    if expected.isrcs & codes:
        return True, 'ISRC compatível'
    # A name in an uploader field is not reliable performer identification on its own.
    explicit = any(info.get(k) for k in ('artists', 'artist', 'track_artist', 'creator'))
    linked = any((info.get('webpage_url') or '').rstrip('/') == link.rstrip('/') for link in expected.catalog_links)
    verified = info.get('channel_is_verified') is True or info.get('uploader_is_verified') is True
    if not (explicit or linked or verified):
        return False, 'ISRC ausente e procedência insuficiente (somente nome do uploader)'
    return True, 'metadados compatíveis; ISRC não confirmado'


def spotify_audio_match(expected, info):
    return spotify_match_reason(expected, info)[0]


def playback_match(request, info):
    if not acceptable_music_result(request, info):
        return False
    if isinstance(request, MusicExpectation) and request.spotify_exact:
        return spotify_audio_match(request, info)
    return True


def require_music_match(request, info):
    if not playback_match(request, info):
        log.info("Resultado rejeitado: título=%r intérprete=%r ISRC=%s duração=%s", str(info.get("title") or "")[:150], sorted(artist_labels(info)), sorted(recording_isrcs(info)), info.get("duration"))
        reason = (spotify_match_reason(request, info)[1] if isinstance(request, MusicExpectation) and request.spotify_exact and acceptable_music_result(request, info) else 'título, intérprete ou versão diferente do pedido')
        raise ValueError('Resultado rejeitado: ' + reason)
    return info


async def search_soundcloud(text, expected=None):
    """Procura no SoundCloud e usa o primeiro resultado que tocar.

    Alguns resultados são protegidos (DRM) ou indisponíveis; nesses
    casos o bot passa para o próximo em vez de desistir.
    """
    entries = await extract_flat_entries(
        f"scsearch{SOUNDCLOUD_TRIES}:{text}",
        SOUNDCLOUD_TRIES,
    )

    last_error = None
    examined = 0
    for entry in entries:
        candidate_title = str(entry.get('title') or '')
        request_text = expected.request if isinstance(expected, MusicExpectation) else text
        if any(re.search(pattern, candidate_title, re.I) and not re.search(pattern, request_text, re.I) for pattern in VARIANT_PATTERNS.values()):
            log.info('SoundCloud: versão modificada ignorada antes da extração')
            continue
        if isinstance(expected, MusicExpectation) and expected.spotify_exact and expected.duration_ms:
            try:
                flat_duration = float(entry.get('duration') or 0) * 1000
            except (TypeError, ValueError, OverflowError):
                flat_duration = 0
            if flat_duration > 0 and abs(flat_duration - expected.duration_ms) > 3000:
                log.info('SoundCloud: duração divergente antes da extração: %r %.1fs versus %.1fs', candidate_title[:120], flat_duration/1000, expected.duration_ms/1000)
                continue
        link = entry.get("url") or entry.get("webpage_url")
        if not link:
            continue
        if examined >= 6:
            break
        key = str(entry.get('id') or link)
        if isinstance(expected, MusicExpectation):
            if key in expected.seen_soundcloud:
                continue
            expected.seen_soundcloud.add(key)
        examined += 1
        try:
            info = require_music_match(expected or text, await extract_info(link, preflight=False))
            await verify_playable_audio(info["url"])
            return info
        except Exception as error:
            last_error = error
            log.warning(
                "SoundCloud: pulei um resultado (%s)",
                clean_error(error)[:120],
            )

    if last_error:
        raise last_error
    raise ValueError("Nenhum áudio reproduzível encontrado.")


NOISE_WORDS = {
    "official", "oficial", "music", "video", "mv", "audio", "lyrics",
    "lyric", "clipe", "hd", "4k", "full", "version",
}


def simplify_query(text):
    """Versão mais simples da busca: sem feat., símbolos e palavras
    como 'Official Music Video'."""
    text = re.sub(r"[\(\[].*?[\)\]]", " ", text)
    text = re.sub(r"\b(feat|ft|featuring)\b\.?.*", " ", text, flags=re.I)
    text = re.sub(r"[^\w\s'-]", " ", text)
    words = [w for w in text.split() if w.lower() not in NOISE_WORDS]
    return " ".join(words)


def query_variants(text):
    """Buscas a tentar no SoundCloud, da mais exata à mais simples."""
    simple = simplify_query(text)
    variants = [text, simple]

    words = simple.split()
    if len(words) > 3:
        variants.append(" ".join(words[:3]))

    seen = set()
    result = []
    for variant in variants:
        key = variant.lower().strip()
        if key and key not in seen:
            seen.add(key)
            result.append(variant.strip())
    return result


# Fontes alternativas: configure instâncias autorizadas, separadas por vírgula.
INVIDIOUS_URLS = [x.strip().rstrip('/') for x in os.getenv('INVIDIOUS_URLS', '').split(',') if x.strip()]
PIPED_URLS = [x.strip().rstrip('/') for x in os.getenv('PIPED_URLS', '').split(',') if x.strip()]
AUDIUS_API = os.getenv('AUDIUS_API', 'https://api.audius.co/v1').rstrip('/')
JAMENDO_CLIENT_ID = os.getenv('JAMENDO_CLIENT_ID', '').strip()
YT_MUSIC_SEARCH = os.getenv('YT_MUSIC_SEARCH', 'true').lower() not in ('0', 'false', 'no')
AUDIUS_API_KEY = os.getenv('AUDIUS_API_KEY', '').strip()
# Safe default: no extraction of YouTube audio or Google authentication.
MUSICBRAINZ_CONTACT = os.getenv('MUSICBRAINZ_CONTACT', 'https://github.com/egirlsakura/Neko').strip()
MUSICBRAINZ_ENABLED = os.getenv('MUSICBRAINZ_ENABLED', 'true').lower() not in ('0', 'false', 'no')
AUDIOMACK_CONSUMER_KEY = os.getenv('AUDIOMACK_CONSUMER_KEY', '').strip()
AUDIOMACK_CONSUMER_SECRET = os.getenv('AUDIOMACK_CONSUMER_SECRET', '').strip()
SOURCE_STATUS = {}
_mb_lock = asyncio.Lock()
_mb_last = 0.0
_mb_pause_until = 0.0
_mb_cache = {}
ITUNES_METADATA_ENABLED = os.getenv('ITUNES_METADATA_ENABLED', 'true').lower() not in ('0', 'false', 'no')
_itunes_lock = asyncio.Lock()
_itunes_calls = deque()
_itunes_cache = {}
_itunes_pause_until = 0.0
_youtube_blocked_until = 0.0
_INSTANCE_COOLDOWNS = {}


def source_status(source, status):
    SOURCE_STATUS[source] = status
    log.info('Fonte %s: %s', source, status)


class SourceUnavailable(ValueError):
    pass


def source_error(error):
    # Não registra URLs com tokens nem cabeçalhos de autenticação.
    if isinstance(error, aiohttp.ClientResponseError):
        return f'HTTP {error.status}'
    if isinstance(error, (asyncio.TimeoutError, TimeoutError)):
        return 'tempo limite excedido'
    if isinstance(error, SourceUnavailable):
        return str(error)
    if isinstance(error, ValueError):
        # Não incluir URLs ou valores secretos de mensagens arbitrárias.
        known = ('Resultado rejeitado', 'Resposta não contém áudio', 'Áudio vazio',
                 'FFmpeg não conseguiu', 'URL de áudio inválida', 'Redirecionamento')
        message = str(error)
        return message[:140] if message.startswith(known) else 'resposta ou áudio indisponível'
    return type(error).__name__


def youtube_blocked(error):
    text = str(error).lower()
    return 'not a bot' in text or 'sign in to confirm' in text


def record_youtube_error(error):
    global _youtube_blocked_until
    if youtube_blocked(error):
        _youtube_blocked_until = time.monotonic() + 120
        source_status('YouTube', 'autenticação exigida; pausa de 120 s nas novas tentativas')
        return True
    return False


def youtube_on_cooldown():
    return time.monotonic() < _youtube_blocked_until


def normalize_music_query(value):
    # Discord pode enviar URL entre < > ou como link Markdown.
    value = value.strip()
    match = re.fullmatch(r'\[[^\]]*\]\((https?://[^\s]+)\)', value)
    if match:
        value = match.group(1)
    elif value.startswith('<') and value.endswith('>'):
        value = value[1:-1].strip()
    spotify_uri = re.fullmatch(r'spotify:track:([A-Za-z0-9]{22})', value)
    if spotify_uri:
        return 'https://open.spotify.com/track/' + spotify_uri.group(1)
    return value


def spotify_track_id(value):
    try:
        u = urlsplit(normalize_music_query(value))
        if u.hostname not in ('open.spotify.com', 'play.spotify.com'):
            return None
        match = re.fullmatch(r'/(?:intl-[A-Za-z-]+/|embed/)?track/([A-Za-z0-9]{22})/?', u.path)
        return match.group(1) if match else None
    except ValueError:
        return None


def youtube_video_id(value):
    try:
        u = urlsplit(value)
        host = (u.hostname or '').lower()
        if host in ('youtu.be', 'www.youtu.be'):
            vid = u.path.strip('/').split('/')[0]
        elif host == 'youtube.com' or host.endswith('.youtube.com'):
            parts = u.path.strip('/').split('/')
            vid = parse_qs(u.query).get('v', [''])[0]
            if not vid and len(parts) >= 2 and parts[0] in ('shorts', 'live', 'embed'):
                vid = parts[1]
        else:
            return None
        return vid if re.fullmatch(r'[A-Za-z0-9_-]{11}', vid) else None
    except ValueError:
        return None



async def source_json(session, url, params=None, headers=None):
    async with session.get(url, params=params, headers=headers) as response:
        response.raise_for_status()
        return await response.json(content_type=None)


def recording_isrcs(info):
    values = info.get('isrcs') or info.get('isrc') or (info.get('external_ids') or {}).get('isrc') or []
    if isinstance(values, str):
        values = [values]
    if not isinstance(values, (list, tuple, set)):
        return set()
    codes = {re.sub(r'[^A-Z0-9]', '', str(v).upper()) for v in values}
    return {v for v in codes if re.fullmatch(r'[A-Z]{2}[A-Z0-9]{3}[0-9]{7}', v)}


def mb_quote(value):
    return '"' + str(value).replace('\\', '\\\\').replace('"', '\\"') + '"'


async def mb_request(path, params):
    global _mb_last, _mb_pause_until
    key = (path, tuple(sorted(params.items())))
    async with _mb_lock:
        now = time.monotonic()
        cached = _mb_cache.get(key)
        if cached and now - cached[0] < 1800:
            return cached[1]
        if now < _mb_pause_until:
            return {}
        await asyncio.sleep(max(0, 1.1 - (now - _mb_last)))
        _mb_last = time.monotonic()
        try:
            async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=8)) as session:
                payload = await source_json(session, 'https://musicbrainz.org/ws/2/' + path,
                    params, headers={'User-Agent': f'NekoMusicBot/1.1 ({MUSICBRAINZ_CONTACT})'})
            if len(_mb_cache) >= 256:
                _mb_cache.pop(next(iter(_mb_cache)))
            _mb_cache[key] = (time.monotonic(), payload)
            return payload
        except Exception as error:
            if isinstance(error, aiohttp.ClientResponseError) and error.status in (429, 503):
                _mb_pause_until = time.monotonic() + 60
            source_status('MusicBrainz', source_error(error))
            return {}


def mb_record_info(rec):
    credits = [c.get('name') or (c.get('artist') or {}).get('name') for c in rec.get('artist-credit', []) if isinstance(c, dict)]
    return {'title': rec.get('title'), 'artists': [a for a in credits if a],
            'isrcs': list(recording_isrcs(rec)), 'mbid': rec.get('id'),
            'aliases': [a['name'] for a in rec.get('aliases', []) if isinstance(a, dict) and isinstance(a.get('name'), str)]}


async def musicbrainz_recordings(text, expected=None):
    if not MUSICBRAINZ_ENABLED:
        return []
    expected = expected or explicit_expectation(text)
    if expected:
        titles = expected.aliases[:5]
        fields = ' OR '.join(f'recording:{mb_quote(v)} OR alias:{mb_quote(v)}' for v in titles)
        query = f'({fields}) AND artist:{mb_quote(expected.artist)}'
        if expected.spotify_exact and expected.isrcs:
            query += ' AND (' + ' OR '.join('isrc:' + mb_quote(v) for v in sorted(expected.isrcs)) + ')'
    else:
        query = ' AND '.join(mb_quote(w) for w in str(text).split()[:12])
    if not query:
        return []
    payload = await mb_request('recording/', {'query': query, 'fmt': 'json', 'limit': 20})
    found = []
    for rec in payload.get('recordings', []):
        if rec.get('video') is True:
            continue
        info = mb_record_info(rec)
        if not info['artists'] or not info['title']:
            continue
        if (acceptable_music_result(expected, info) if expected else catalog_query_match(text, info)):
            found.append(info)
        elif expected and music_label(expected.artist) in artist_labels(info):
            # Alias must be explicitly present in the catalog, not just a search hit.
            for alias in info['aliases']:
                if acceptable_music_result(expected, dict(info, title=alias)):
                    if not any(re.search(p, info['title'], re.I) and not re.search(p, expected.request, re.I) for p in VARIANT_PATTERNS.values()):
                        found.append(info)
                    break
    if expected and len({r['mbid'] for r in found}) == 1 and found and found[0]['mbid']:
        # Fetch recording-level ISRCs and official URL relationships when available.
        detail = await mb_request('recording/' + quote(found[0]['mbid'], safe=''),
            {'inc': 'artist-credits+isrcs+aliases+url-rels', 'fmt': 'json'})
        if detail.get('id') == found[0]['mbid']:
            extra = mb_record_info(detail)
            found[0]['isrcs'] = sorted(recording_isrcs(found[0]) | recording_isrcs(extra))
            found[0]['aliases'] = list(dict.fromkeys(found[0]['aliases'] + extra['aliases']))
            links = []
            for relation in detail.get('relations', []):
                url = (relation.get('url') or {}).get('resource', '')
                try:
                    host = urlsplit(url).hostname or ''
                except ValueError:
                    continue
                if url.startswith('https://') and (host in {'soundcloud.com','www.soundcloud.com','open.spotify.com','music.apple.com','www.youtube.com','youtu.be','music.youtube.com','www.deezer.com','www.qobuz.com','bandcamp.com'} or host.endswith('.bandcamp.com')):
                    links.append(url)
            found[0]['links'] = list(dict.fromkeys(links))[:6]
    source_status('MusicBrainz', f'{len(found)} gravação(ões) compatível(is)')
    return found


def merge_recordings(expected, rows):
    if not expected:
        return
    distinct = {r.get('mbid') for r in rows if r.get('mbid')}
    if len(distinct) != 1:
        return
    for r in rows:
        if music_label(expected.artist) not in artist_labels(r):
            continue
        expected.add_aliases(r.get('title'), *r.get('aliases', []))
        if not expected.spotify_exact:
            expected.isrcs.update(recording_isrcs(r))
        expected.catalog_links.extend(x for x in r.get('links', []) if x not in expected.catalog_links)


async def itunes_request(path, params):
    global _itunes_pause_until
    key = (path, tuple(sorted(params.items())))
    async with _itunes_lock:
        now = time.monotonic()
        cached = _itunes_cache.get(key)
        if cached and now - cached[0] < 900:
            return cached[1]
        if now < _itunes_pause_until:
            return []
        while _itunes_calls and now - _itunes_calls[0] >= 60:
            _itunes_calls.popleft()
        # Limit to 18 requests per rolling minute, below the documented approximate 20.
        if len(_itunes_calls) >= 18:
            source_status('Apple / iTunes', 'limite local de consultas; tente mais tarde')
            return []
        _itunes_calls.append(now)
        try:
            async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=6)) as session:
                data = await source_json(session, 'https://itunes.apple.com/' + path, params)
            # Metadata only. Never retain or play preview URLs.
            rows = [{k: row.get(k) for k in ('kind','trackId','artistName','trackName','trackTimeMillis','trackViewUrl')}
                    for row in data.get('results', []) if isinstance(row, dict) and row.get('kind') == 'song']
            if len(_itunes_cache) >= 128:
                _itunes_cache.pop(next(iter(_itunes_cache)))
            _itunes_cache[key] = (time.monotonic(), rows)
            return rows
        except Exception as error:
            if isinstance(error, aiohttp.ClientResponseError) and error.status in (429, 503):
                _itunes_pause_until = time.monotonic() + 60
            source_status('Apple / iTunes', source_error(error))
            return []


def catalog_regions(title):
    if re.search(r'[\uac00-\ud7af\u1100-\u11ff]', title):
        return ('KR', 'US')
    if re.search(r'[\u3040-\u30ff]', title):
        return ('JP', 'US')
    if re.search(r'[\u3400-\u9fff]', title):
        return ('JP', 'TW', 'US')
    return ('US', 'JP')


def catalog_info(row):
    return {'title': row.get('trackName'), 'artist': row.get('artistName')}


async def discover_itunes(text):
    """Catalog metadata only: discover a unique performer/title from plain text."""
    if not ITUNES_METADATA_ENABLED:
        return []
    found = []
    for country in catalog_regions(text):
        rows = await itunes_request('search', {'term': text, 'country': country,
            'media': 'music', 'entity': 'song', 'limit': 20,
            'lang': 'ja_jp' if country == 'JP' else 'en_us'})
        for row in rows:
            info = {'title': row.get('trackName'), 'artists': [row.get('artistName') or ''], 'aliases': []}
            if catalog_query_match(text, info):
                found.append(info)
        if found:
            break
    return found


async def enrich_itunes(expected):
    if not ITUNES_METADATA_ENABLED or not expected:
        return
    regions = catalog_regions(expected.title)
    anchor = None
    # Require exact known title and artist to anchor the cross-storefront ID.
    for country in regions:
        for title in list(dict.fromkeys([expected.title, *expected.aliases[:1]])):
            rows = await itunes_request('search', {'term': f'{expected.artist} {title}', 'country': country,
                'media': 'music', 'entity': 'song', 'limit': 12, 'lang': 'ja_jp' if country == 'JP' else 'en_us'})
            matches = [r for r in rows if r.get('trackId') and acceptable_music_result(expected, catalog_info(r))]
            ids = {r['trackId'] for r in matches}
            if len(ids) == 1:
                anchor = matches[0]
                break
            # Ambiguous editions: do not link different recordings by title alone.
        if anchor:
            break
    if not anchor:
        source_status('Apple / iTunes', 'sem edição única confirmada')
        return
    duration = anchor.get('trackTimeMillis')
    rows = [anchor]
    for country in regions[:3]:
        rows += await itunes_request('lookup', {'id': anchor['trackId'], 'country': country,
             'lang': 'ja_jp' if country == 'JP' else 'en_us'})
    for row in rows:
        title, artist = row.get('trackName'), row.get('artistName')
        other_duration = row.get('trackTimeMillis')
        if not title or row.get('trackId') != anchor['trackId'] or music_label(artist) != music_label(expected.artist):
            continue
        if duration and other_duration and abs(duration - other_duration) > 2000:
            continue
        if any(re.search(p, title, re.I) and not re.search(p, expected.request, re.I) for p in VARIANT_PATTERNS.values()):
            continue
        expected.add_aliases(title)
        link = row.get('trackViewUrl') or ''
        if link.startswith('https://') and urlsplit(link).hostname in ('music.apple.com','itunes.apple.com') and link not in expected.catalog_links:
            expected.catalog_links.append(link)
    source_status('Apple / iTunes', 'metadados e links de catálogo; sem áudio')


async def audiomack_catalog(text, expected):
    # Official, signed discovery only. Streaming/rebroadcast requires separate permission.
    if not (AUDIOMACK_CONSUMER_KEY and AUDIOMACK_CONSUMER_SECRET):
        return []
    def fetch():
        import requests
        from requests_oauthlib import OAuth1
        auth = OAuth1(AUDIOMACK_CONSUMER_KEY, AUDIOMACK_CONSUMER_SECRET)
        response = requests.get('https://api.audiomack.com/v1/search',
            params={'q': text, 'show': 'songs', 'limit': 10}, auth=auth,
            timeout=12, allow_redirects=False)
        if response.status_code != 200:
            raise RuntimeError(f'HTTP {response.status_code}')
        return response.json()
    try:
        payload = await asyncio.wait_for(asyncio.to_thread(fetch), timeout=15)
        rows = payload.get('results', []) if isinstance(payload, dict) else payload
        result = []
        for item in rows if isinstance(rows, list) else []:
            if not isinstance(item, dict):
                continue
            artist = item.get('artist')
            if isinstance(artist, dict):
                artist = artist.get('name')
            info = {'title': item.get('title'), 'artist': artist, 'isrc': item.get('isrc')}
            if not acceptable_music_result(expected, info):
                continue
            uploader = item.get('uploader') or {}
            user_slug = uploader.get('url_slug') if isinstance(uploader, dict) else None
            slug = item.get('url_slug')
            if user_slug and slug and all(re.fullmatch(r'[A-Za-z0-9_-]+', x) for x in (user_slug, slug)):
                result.append(f'https://audiomack.com/{user_slug}/song/{slug}')
        source_status('Audiomack', f'{len(result)} link(s) de catálogo; sem retransmissão')
        return list(dict.fromkeys(result))[:5]
    except Exception as error:
        source_status('Audiomack', type(error).__name__)
        return []


async def check_audio(session, url, headers=None):
    if not isinstance(url, str) or not url.startswith(('https://', 'http://')):
        raise ValueError('URL de áudio inválida')
    # Audius pode redirecionar ao servidor de mídia. Não repassar chaves a terceiros.
    async with session.get(url, headers={**(headers or {}), 'Range': 'bytes=0-1023'},
                           allow_redirects=not bool(headers)) as response:
        if response.status in (301, 302, 303, 307, 308) and headers:
            location = response.headers.get('Location')
            if not location:
                raise ValueError('Redirecionamento sem destino')
            resolved = urljoin(url, location)
        else:
            response.raise_for_status()
            kind = response.headers.get('Content-Type', '').lower()
            if not (kind.startswith(('audio/', 'video/')) or 'octet-stream' in kind):
                raise ValueError('Resposta não contém áudio direto')
            if not await response.content.read(1):
                raise ValueError('Áudio vazio')
            resolved = str(response.url)
    if not resolved.startswith(('https://', 'http://')):
        raise ValueError('Redirecionamento inválido')
    await verify_playable_audio(resolved)
    return resolved


def instance_temporary_failure(error):
    return (isinstance(error, aiohttp.ClientResponseError) and error.status in (403, 429, 500, 502, 503, 504)) or isinstance(error, (asyncio.TimeoutError, TimeoutError, aiohttp.ClientConnectionError))


async def alternate_youtube(text, source, video_id=None, expected=None):
    endpoints = INVIDIOUS_URLS if source == 'Invidious' else PIPED_URLS
    if not endpoints:
        source_status(source, 'não configurado')
        raise ValueError(source + ': configure uma instância autorizada')
    source_status(source, 'consultando instâncias configuradas')
    failures = []
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=8)) as session:
        for base in endpoints[:8]:
            host = urlsplit(base).hostname or 'instância'
            if urlsplit(base).scheme != 'https' or not urlsplit(base).hostname:
                failures.append(f'{host}: URL HTTPS inválida')
                continue
            cooldown = _INSTANCE_COOLDOWNS.get((source, base), 0)
            if time.monotonic() < cooldown:
                failures.append(f'{host}: em pausa após falha recente')
                continue
            try:
                if video_id:
                    ids = [video_id]
                elif source == 'Invidious':
                    results = await source_json(session, base + '/api/v1/search', {'q': text, 'type': 'video'})
                    ids = [r.get('videoId') for r in results if r.get('type') == 'video'][:3]
                else:
                    results = await source_json(session, base + '/search', {'q': text, 'filter': 'videos'})
                    ids = [m.group(1) for r in results.get('items', []) if (m := re.search(r'[?&]v=([\w-]{11})', r.get('url', '')))][:3]
                for vid in filter(None, ids):
                    try:
                        if source == 'Invidious':
                            data = await source_json(session, base + '/api/v1/videos/' + vid)
                            streams = [r for r in data.get('adaptiveFormats', []) if r.get('type', '').startswith('audio/')]
                            artist = data.get('author')
                            duration = data.get('lengthSeconds')
                        else:
                            data = await source_json(session, base + '/streams/' + vid)
                            streams = data.get('audioStreams', [])
                            artist = data.get('uploader')
                            duration = data.get('duration')
                        returned_id = data.get('videoId')
                        if returned_id and returned_id != vid:
                            raise SourceUnavailable('ID retornado diferente do solicitado')
                        if not video_id or expected is not None:
                            require_music_match(expected or text, {'title': data.get('title'), 'uploader': artist})
                        if not streams:
                            raise SourceUnavailable('nenhum stream de áudio na resposta')
                        streams = sorted(streams, key=lambda stream: int(stream.get('bitrate') or 0) if str(stream.get('bitrate') or 0).isdigit() else 0, reverse=True)
                        for stream in streams[:4]:
                            try:
                                stream_url = stream.get('url')
                                if not stream_url:
                                    raise SourceUnavailable('stream sem URL')
                                url = await check_audio(session, urljoin(base + '/', stream_url))
                                source_status(source, 'áudio encontrado')
                                return {'title': data.get('title') or text, 'uploader': artist, 'duration': duration, 'url': url, 'webpage_url': 'https://www.youtube.com/watch?v=' + vid}
                            except Exception as error:
                                detail = source_error(error)
                                failures.append(f'{host}: {detail}')
                                log.warning('%s [%s]: stream indisponível (%s)', source, host, detail)
                    except Exception as error:
                        detail = source_error(error)
                        failures.append(f'{host}: {detail}')
                        log.warning('%s [%s]: vídeo indisponível (%s)', source, host, detail)
                        if instance_temporary_failure(error):
                            _INSTANCE_COOLDOWNS[(source, base)] = time.monotonic() + 180
                            break
            except Exception as error:
                detail = source_error(error)
                failures.append(f'{host}: {detail}')
                log.warning('%s [%s]: instância indisponível (%s)', source, host, detail)
                if instance_temporary_failure(error):
                    _INSTANCE_COOLDOWNS[(source, base)] = time.monotonic() + 180
    summary = '; '.join(dict.fromkeys(failures))[:260] or 'nenhum resultado'
    source_status(source, summary)
    raise SourceUnavailable(summary)


async def search_audius(text, expected=None):
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=12)) as session:
        # AUDIUS_API_KEY recebe o API Bearer Token do painel Audius.
        token = AUDIUS_API_KEY.removeprefix('Bearer ').strip()
        headers = {'Authorization': 'Bearer ' + token} if token else None
        data = await source_json(session, AUDIUS_API + '/tracks/search', {'query': text, 'app_name': 'Neko', 'limit': 12}, headers=headers)
        for track in data.get('data', [])[:12]:
            if not track.get('id') or track.get('is_streamable') is False or (track.get('access') or {}).get('stream') is False:
                continue
            if not playback_match(expected or text, {'title': track.get('title'), 'uploader': (track.get('user') or {}).get('name'), 'isrc': track.get('isrc'), 'duration': track.get('duration')}):
                continue
            try:
                url = await check_audio(session, AUDIUS_API + '/tracks/' + quote(str(track['id']), safe='') + '/stream?app_name=Neko', headers=headers)
                return {'title': track.get('title'), 'uploader': (track.get('user') or {}).get('name'), 'duration': track.get('duration'), 'isrc': track.get('isrc'), 'url': url, 'webpage_url': 'https://audius.co' + (track.get('permalink') or '')}
            except Exception as error:
                log.warning('Audius: áudio rejeitado: %s', source_error(error))
                continue
    raise ValueError('Audius: nenhum áudio disponível')


async def ytmusic_candidates(text):
    """Pesquisa metadados de músicas/clipes; não é uma API de reprodução."""
    if not YT_MUSIC_SEARCH or YTMusic is None:
        return []
    def search():
        client = YTMusic()
        results = client.search(text, filter="songs", limit=4)
        if not results:
            results = client.search(text, filter="videos", limit=4)
        candidates = []
        for item in results:
            vid = item.get("videoId") or ""
            if re.fullmatch(r"[A-Za-z0-9_-]{11}", vid):
                artists = ", ".join(a.get("name", "") for a in item.get("artists", []))
                candidates.append((vid, item.get("title") or text, artists))
        return candidates[:3]
    try:
        return await asyncio.wait_for(asyncio.to_thread(search), timeout=12)
    except Exception as error:
        log.warning("YouTube Music (busca): %s", type(error).__name__)
        return []


# Cache limitado de respostas de catálogo (somente metadados e URL de stream).
# Não baixa músicas, não varre o catálogo inteiro, não mantém respostas negativas.
_jamendo_catalog_cache = (0.0, [])
_jamendo_catalog_lock = asyncio.Lock()


async def jamendo_rows(session, path, params):
    base = {"client_id": JAMENDO_CLIENT_ID, "format": "json"}
    result = await source_json(session, "https://api.jamendo.com/v3.0/" + path + "/", {**base, **params})
    if result.get("headers", {}).get("status") != "success":
        log.warning("Jamendo: API retornou código %s", result.get("headers", {}).get("code"))
        raise ValueError("Jamendo: erro na resposta da API")
    rows = result.get("results", [])
    log.info("Jamendo: %s (%s) retornou %d resultado(s)", path, ",".join(params), len(rows))
    if path == "artists/tracks":
        return [{**track, "artist_name": artist.get("name")}
                for artist in rows for track in artist.get("tracks", [])]
    return rows


async def jamendo_catalog_page(session):
    global _jamendo_catalog_cache
    async with _jamendo_catalog_lock:
        expires, rows = _jamendo_catalog_cache
        if rows and time.monotonic() < expires:
            return rows
        # Reproduz exatamente a consulta sem filtros que funcionou na FadeHost.
        rows = await jamendo_rows(session, "tracks", {"limit": 20})
        if rows:
            _jamendo_catalog_cache = (time.monotonic() + 300, rows)
        return rows


async def search_jamendo(text, expected=None):
    if not JAMENDO_CLIENT_ID:
        raise ValueError("Jamendo não configurado")
    if not isinstance(expected, MusicExpectation):
        expected = explicit_expectation(text)
    if expected is None:
        raise ValueError("Jamendo: intérprete não identificado")
    # Cada combinação é tentada uma vez por pedido, inclusive na etapa lenta.
    signature = (music_label(expected.artist), tuple(sorted(expected.titles)),
                 tuple(sorted(expected.isrcs)), expected.duration_ms, expected.spotify_exact)
    attempts = getattr(expected, '_jamendo_attempts', set())
    if signature in attempts:
        raise ValueError("Jamendo: consulta já realizada neste pedido")
    attempts.add(signature)
    expected._jamendo_attempts = attempts
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=6)) as session:
        # Em paralelo: rotas de pesquisa e a pequena página pública de catálogo.
        # Sem type/audioformat na primeira tentativa para evitar filtros desnecessários.
        calls = [jamendo_catalog_page(session),
                 jamendo_rows(session, "tracks", {"limit": 40, "artist_name": expected.artist}),
                 jamendo_rows(session, "tracks", {"limit": 40, "search": text, "type": "single albumtrack"}),
                 jamendo_rows(session, "artists/tracks", {"limit": 5, "namesearch": expected.artist,
                              "track_type": "single albumtrack"}),
                 jamendo_rows(session, "tracks", {"limit": 40, "namesearch": expected.title,
                              "type": "single albumtrack"})]
        tasks = [asyncio.create_task(call) for call in calls]
        seen = set()
        try:
            for completed in asyncio.as_completed(tasks):
                try:
                    rows = await completed
                except Exception as error:
                    log.info("Jamendo: rota indisponível (%s)", source_error(error))
                    continue
                for track in rows:
                    info = {"title": track.get("name"), "artist": track.get("artist_name"),
                            "duration": track.get("duration"), "isrc": track.get("isrc"),
                            "webpage_url": track.get("shareurl") or "https://www.jamendo.com/track/" + str(track.get("id", "")),
                            "source_name": "Jamendo"}
                    if not playback_match(expected, info):
                        continue
                    url = track.get("audio")
                    if not isinstance(url, str) or not url.startswith(("https://", "http://")):
                        continue
                    ident = (track.get("id"), url)
                    if ident in seen:
                        continue
                    seen.add(ident)
                    try:
                        # O teste real da FadeHost confirmou que FFmpeg abre o campo audio.
                        # Não exigir HTTP Range/Content-Type, que podem variar no CDN.
                        if AUDIO_PREFLIGHT and shutil.which("ffmpeg"):
                            await verify_playable_audio(url)
                            info["url"] = url
                        else:
                            info["url"] = await check_audio(session, url)
                        log.info("Jamendo: áudio validado, faixa=%s intérprete=%r título=%r", track.get("id"), info["artist"], info["title"])
                        return info
                    except Exception as error:
                        log.warning("Jamendo: áudio rejeitado: %s", source_error(error))
        finally:
            for task in tasks:
                if not task.done():
                    task.cancel()
            await asyncio.gather(*tasks, return_exceptions=True)
    raise ValueError("Jamendo: nenhum áudio disponível")


# Open catalogs: only public files with explicit upstream license metadata.
# No new credentials; no extraction of previews or restricted content.
OPENVERSE_ENABLED = os.getenv('OPENVERSE_ENABLED', 'true').lower() not in ('0', 'false', 'no')
ARCHIVE_AUDIO_ENABLED = os.getenv('ARCHIVE_AUDIO_ENABLED', 'true').lower() not in ('0', 'false', 'no')
_open_metadata_cache = {}


def open_license(value):
    """Conservative allowlist of CC licenses; NC only for non-commercial use."""
    if isinstance(value, list):
        values = [open_license(v) for v in value]
        return values[0] if values and all(v and v == values[0] for v in values) else None
    if not isinstance(value, str):
        return None
    u = urlsplit(value.strip())
    if u.scheme not in ('http', 'https') or u.hostname not in ('creativecommons.org', 'www.creativecommons.org') or u.username or u.password:
        return None
    path = u.path.strip('/').lower()
    m = re.fullmatch(r'licenses/(by|by-sa|by-nc|by-nc-sa)/(1\.0|2\.0|2\.5|3\.0|4\.0)(?:/deed(?:\.[a-z-]+)?|/legalcode)?', path)
    if m:
        return f'https://creativecommons.org/licenses/{m[1]}/{m[2]}/'
    if path in ('publicdomain/zero/1.0', 'publicdomain/mark/1.0'):
        return 'https://creativecommons.org/' + path + '/'
    return None


def open_duration(value):
    try:
        if isinstance(value, str) and ':' in value:
            total = 0.0
            for part in value.split(':'):
                total = total * 60 + float(part)
            value = total
        v = float(value)
        return v if 30 <= v <= 7200 else None
    except (ValueError, TypeError, OverflowError):
        return None


def scalar_name(value):
    if isinstance(value, list):
        return value[0] if len(value) == 1 and isinstance(value[0], str) else ''
    return value if isinstance(value, str) else ''


async def open_cached_json(session, url, params=None):
    key = (url, tuple(sorted((k, str(v)) for k, v in (params or {}).items())))
    now = time.monotonic()
    cached = _open_metadata_cache.get(key)
    if cached and cached[0] > now:
        return cached[1]
    data = await source_json(session, url, params)
    if len(_open_metadata_cache) >= 256:
        _open_metadata_cache.pop(next(iter(_open_metadata_cache)))
    _open_metadata_cache[key] = (now + 300, data)
    return data


def archive_identifier(value):
    return value if isinstance(value, str) and re.fullmatch(r'[A-Za-z0-9_.-]{1,180}', value) and value not in ('.', '..') else None


def archive_candidates(data, ident, expected):
    if not isinstance(data, dict) or data.get('is_dark') or data.get('is_dark') == 'true':
        return []
    md = data.get('metadata') or {}
    if md.get('mediatype') not in ('audio', 'etree') or str(md.get('access-restricted-item', '')).lower() in ('true', '1', 'yes'):
        return []
    license_url = open_license(md.get('licenseurl'))
    creator = scalar_name(md.get('creator'))
    if not license_url or not creator or music_label(creator) != music_label(expected.artist):
        return []
    files = data.get('files') or []
    originals = [f for f in files if isinstance(f, dict) and f.get('source') == 'original' and str(f.get('name', '')).lower().endswith(AUDIO_EXTS)]
    results = []
    for f in files:
        if not isinstance(f, dict):
            continue
        name = f.get('name')
        if not isinstance(name, str) or not name.lower().endswith(AUDIO_EXTS) or any(x in ('', '.', '..') for x in name.split('/')) or '\\' in name or str(f.get('private', '')).lower() in ('true', '1', 'yes'):
            continue
        # Reject samples and derivative files without a corresponding original.
        if re.search(r'(?:^|[\W_])(?:preview|sample|snippet|excerpt|teaser)(?:[\W_]|$)', name, re.I):
            continue
        if f.get('source') != 'original' and not any(f.get('original') == o.get('name') for o in originals):
            continue
        # Require a track title and declared creator; never infer from random filename.
        title = scalar_name(f.get('title'))
        if not title and len(originals) == 1 and (f is originals[0] or f.get('original') == originals[0].get('name')):
            title = scalar_name(md.get('title'))
        artist = scalar_name(f.get('artist')) or creator
        duration = open_duration(f.get('length'))
        if not title or not duration or (f.get('licenseurl') and open_license(f.get('licenseurl')) != license_url):
            continue
        info = {'title': title, 'artist': artist, 'duration': duration,
                'url': 'https://archive.org/download/' + quote(ident, safe='') + '/' + quote(name, safe='/'),
                'webpage_url': 'https://archive.org/details/' + quote(ident, safe=''),
                'license_url': license_url, 'query': expected.request}
        if playback_match(expected, info):
            results.append(info)
    return sorted(results, key=lambda x: not x['url'].lower().endswith('.mp3'))[:2]


async def archive_item(session, ident, expected):
    if not archive_identifier(ident):
        return []
    data = await open_cached_json(session, 'https://archive.org/metadata/' + quote(ident, safe=''))
    return archive_candidates(data, ident, expected)


async def validate_open_candidate(session, info):
    # The URL is built from a known provider's metadata, not an arbitrary Openverse URL.
    if AUDIO_PREFLIGHT and shutil.which('ffmpeg'):
        await verify_playable_audio(info['url'])
    else:
        info['url'] = await check_audio(session, info['url'])
    return info


async def search_archive_audio(text, expected=None):
    if not ARCHIVE_AUDIO_ENABLED or not isinstance(expected, MusicExpectation):
        raise SourceUnavailable('Internet Archive: pesquisa desativada ou sem identificação')
    # JSON search uses bounded metadata queries; no crawling of the full archive.
    def phrase(v):
        return '"' + str(v).replace('\\', '\\\\').replace('"', '\\"')[:200] + '"'
    titles = ' OR '.join('title:' + phrase(t) for t in expected.aliases[:3])
    q = 'mediatype:audio AND creator:' + phrase(expected.artist) + ' AND (' + titles + ')'
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=5)) as session:
        data = await open_cached_json(session, 'https://archive.org/advancedsearch.php',
                                      {'q': q, 'fl[]': 'identifier', 'rows': 8, 'page': 1, 'output': 'json'})
        ids = list(dict.fromkeys(d.get('identifier') for d in data.get('response', {}).get('docs', []) if archive_identifier(d.get('identifier'))))[:6]
        rows = await asyncio.gather(*(archive_item(session, ident, expected) for ident in ids), return_exceptions=True)
        for candidates in rows:
            if isinstance(candidates, BaseException):
                continue
            for info in candidates:
                try:
                    return await validate_open_candidate(session, info)
                except Exception as error:
                    log.info('Internet Archive: áudio rejeitado (%s)', source_error(error))
    raise SourceUnavailable('Internet Archive: nenhuma faixa compatível com licença explícita')


async def openverse_upstream(session, row, expected):
    # Openverse itself does not verify rights. Re-read original metadata.
    landing = urlsplit(str(row.get('foreign_landing_url') or ''))
    if landing.username or landing.password or landing.scheme not in ('http', 'https'):
        return []
    if landing.hostname in ('archive.org', 'www.archive.org'):
        parts = landing.path.strip('/').split('/')
        if len(parts) >= 2 and parts[0] in ('details', 'download'):
            return await archive_item(session, parts[1], expected)
    if landing.hostname in ('jamendo.com', 'www.jamendo.com') and JAMENDO_CLIENT_ID:
        m = re.match(r'^/track/(\d+)(?:/|$)', landing.path)
        if not m:
            return []
        tracks = await jamendo_rows(session, 'tracks', {'id': m[1], 'limit': 5})
        results = []
        for t in tracks:
            if str(t.get('id')) != m[1]:
                continue
            license_url = open_license(t.get('license_ccurl'))
            url = t.get('audio') or ''
            host = urlsplit(url).hostname or ''
            if not license_url or urlsplit(url).scheme != 'https' or not (host == 'jamendo.com' or host.endswith('.jamendo.com')):
                continue
            info = {'title': t.get('name'), 'artist': t.get('artist_name'), 'duration': open_duration(t.get('duration')),
                    'isrc': t.get('isrc'), 'url': url, 'webpage_url': 'https://www.jamendo.com/track/' + m[1],
                    'license_url': license_url, 'query': expected.request}
            if info['duration'] and playback_match(expected, info):
                results.append(info)
        return results
    return []


async def search_openverse(text, expected=None):
    if not OPENVERSE_ENABLED or not isinstance(expected, MusicExpectation):
        raise SourceUnavailable('Openverse: pesquisa desativada ou sem identificação')
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=5)) as session:
        data = await open_cached_json(session, 'https://api.openverse.org/v1/audio/',
                                      {'q': text, 'page_size': 20, 'category': 'music'})
        rows = []
        for r in data.get('results', []):
            if not isinstance(r, dict) or not open_license(r.get('license_url')):
                continue
            duration = open_duration((r.get('duration') or 0) / 1000) if isinstance(r.get('duration'), (int, float)) else None
            info = {'title': r.get('title'), 'artist': r.get('creator'), 'duration': duration}
            if duration and playback_match(expected, info):
                rows.append(r)
        candidates = await asyncio.gather(*(openverse_upstream(session, r, expected) for r in rows[:4]), return_exceptions=True)
        for group in candidates:
            if isinstance(group, BaseException):
                continue
            for info in group:
                try:
                    return await validate_open_candidate(session, info)
                except Exception as error:
                    log.info('Openverse: áudio rejeitado (%s)', source_error(error))
    raise SourceUnavailable('Openverse: nenhuma faixa compatível com licença confirmada na fonte')


async def race_music_sources(expected, sources, timeout):
    """Primeira faixa validada vence; não espera fontes mais lentas."""
    async def attempt(source, finder, queries):
        source_status(source, 'pesquisando')
        for query in queries:
            try:
                info = require_music_match(expected, await finder(query, expected=expected))
                info['source_name'] = source
                source_status(source, 'áudio encontrado; ISRC correspondente' if expected.isrcs & recording_isrcs(info) else 'áudio encontrado; título e intérprete, ISRC não confirmado')
                return info
            except Exception as error:
                source_status(source, source_error(error))
        return None
    tasks = {asyncio.create_task(attempt(source, finder, queries)): source
             for source, finder, queries in sources if queries}
    if not tasks:
        return None
    try:
        for completed in asyncio.as_completed(tasks, timeout=timeout):
            info = await completed
            if info is not None:
                return info
    except asyncio.TimeoutError:
        for task, source in tasks.items():
            if not task.done():
                source_status(source, 'tempo limite de busca excedido')
    finally:
        for task in tasks:
            if not task.done():
                task.cancel()
        await asyncio.gather(*tasks, return_exceptions=True)
    return None


def local_match_info(expected):
    """Find a unique tagged file already supplied by the user; never download audio."""
    if expected is None or MutagenFile is None:
        return None
    matches = []
    for filename in list_local_files():
        try:
            path = safe_music_path(filename)
            audio = MutagenFile(path, easy=True)
            if audio is None or not audio.info:
                continue
            tags = audio.tags or {}
            artists = list(tags.get('artist') or [])
            titles = list(tags.get('title') or [])
            if not artists or len(titles) != 1:
                continue
            info = {'title': titles[0], 'artists': artists, 'artist': artists[0],
                    'isrcs': list(tags.get('isrc') or []), 'duration': float(audio.info.length),
                    'url': path, 'query': 'local:' + filename, 'local': True,
                    'source_name': 'Arquivo local'}
            if playback_match(expected, info):
                matches.append(info)
                if len(matches) > 1:
                    return None
        except Exception:
            continue
    return matches[0] if matches else None


async def _search_both_orders(text, skip_youtube=False, video_id=None, skip_alternates=False, reference_isrc=None, expected=None):
    options = [expected] if expected is not None else explicit_expectations(text)
    if not options:
        return await _search_text_impl(text, skip_youtube, video_id, skip_alternates, reference_isrc, expected)
    # Prefer an authorized file already in the library over any remote search.
    for identity in options:
        local = await asyncio.to_thread(local_match_info, identity)
        if local is not None:
            return local
    if len(options) == 1:
        return await _search_text_impl(text, skip_youtube, video_id, skip_alternates, reference_isrc, options[0])
    async def attempt(identity, delay):
        if delay:
            await asyncio.sleep(delay)
        return await _search_text_impl(text, skip_youtube, video_id, skip_alternates, reference_isrc, identity)
    # Standard artist-first queries get a head start. Both orientations require
    # independent full performer/title verification and share the outer deadline.
    tasks = [asyncio.create_task(attempt(identity, i * 2)) for i, identity in enumerate(options)]
    errors = []
    try:
        for task in asyncio.as_completed(tasks):
            try:
                return await task
            except Exception as error:
                errors.append(error)
        raise errors[0] if errors else SourceUnavailable('Nenhuma versão confirmada encontrada.')
    finally:
        for task in tasks:
            if not task.done():
                task.cancel()
        await asyncio.gather(*tasks, return_exceptions=True)


async def search_text(text, skip_youtube=False, video_id=None, skip_alternates=False, reference_isrc=None, expected=None):
    try:
        return await asyncio.wait_for(_search_both_orders(text, skip_youtube, video_id, skip_alternates, reference_isrc, expected), timeout=35)
    except asyncio.TimeoutError as error:
        raise SourceUnavailable('Tempo limite de busca atingido (35 segundos). Nenhuma versão não confirmada foi reproduzida. Tente Artista - Música ou um link exato.') from error


async def _search_text_impl(text, skip_youtube=False, video_id=None, skip_alternates=False, reference_isrc=None, expected=None):
    """Resolve performer first; never authorize playback on title keywords alone."""
    last_error = None
    expected = expected or explicit_expectation(text)
    exact_spotify = bool(expected and expected.spotify_exact)
    # A busca rápida só aceita identificação explícita ou referência Spotify já validada.
    if expected and not reference_isrc:
        log.info('Identificação inicial: intérprete=%r título=%r aliases=%r', expected.artist, expected.title, expected.aliases)
        direct = expected.queries()[:1]
        sources = [('Audius', search_audius, direct)]
        if JAMENDO_CLIENT_ID:
            sources.append(('Jamendo', search_jamendo, direct))
        fast = await race_music_sources(expected, sources, timeout=14)
        if fast is not None:
            return fast
    async def enrich_with_limit():
        if expected and not exact_spotify and not known_title_aliases(expected.artist, expected.title):
            try:
                await asyncio.wait_for(enrich_itunes(expected), timeout=5)
            except asyncio.TimeoutError:
                source_status('Apple / iTunes', 'tempo limite de enriquecimento; continuando a busca')
            except Exception as error:
                source_status('Apple / iTunes', source_error(error))

    async def recordings_with_limit():
        try:
            return await asyncio.wait_for(musicbrainz_recordings(text, expected), timeout=5) if not exact_spotify or expected.isrcs else []
        except asyncio.TimeoutError:
            source_status("MusicBrainz", "tempo limite de metadados")
            return []
        except Exception as error:
            source_status("MusicBrainz", source_error(error))
            return []

    async def discover_with_limit():
        if expected is not None:
            return []
        try:
            return await asyncio.wait_for(discover_itunes(text), timeout=6)
        except Exception as error:
            source_status('Apple / iTunes', source_error(error))
            return []

    _, recordings, apple_records = await asyncio.gather(enrich_with_limit(), recordings_with_limit(), discover_with_limit())
    if exact_spotify:
        recordings = [r for r in recordings if expected.isrcs & recording_isrcs(r) and artist_labels(r) == expected.spotify_artists]
    if expected is None and (recordings or apple_records):
        rows = recordings + apple_records
        identities = set()
        for r in rows:
            aliases = known_title_aliases(r['artists'][0], r['title'])
            identities.add((music_label(r['artists'][0]), music_label(aliases[0] if aliases else r['title'])))
        if len(identities) > 1:
            choices = '; '.join(dict.fromkeys(f"{r['artists'][0]} - {r['title']}" for r in rows))[:180]
            raise SourceUnavailable('Mais de uma correspondência. Use /play Artista - Música: ' + choices)
        first = rows[0]
        expected = MusicExpectation(text, first['artists'][0], first['title'], (requested_title_alias(text, first['artists'][0]),))
        log.info('Identificação por catálogo (texto livre): intérprete=%r título=%r', expected.artist, expected.title)
        local = await asyncio.to_thread(local_match_info, expected)
        if local is not None:
            return local
    if expected:
        merge_recordings(expected, recordings)
        if reference_isrc:
            expected.isrcs = recording_isrcs({'isrc': reference_isrc})
    if exact_spotify:
        # Never use the YouTube extraction path for Spotify references.
        skip_youtube = skip_alternates = True
    metadata = await ytmusic_candidates(text) if YOUTUBE_AUDIO_ENABLED and not exact_spotify else []
    candidates = []
    for vid, title, artist in metadata:
        if not artist or not acceptable_music_result(expected or text, {'title': title, 'artist': artist}):
            continue
        candidates.append((vid, title, artist))
    if YOUTUBE_AUDIO_ENABLED and YT_MUSIC_SEARCH and not exact_spotify:
        source_status('YouTube Music', f'{len(candidates)} resultado(s) de metadados')
    if not YOUTUBE_AUDIO_ENABLED:
        skip_youtube = True
        skip_alternates = True
        source_status('YouTube', 'extração desativada; use /youtube')
    if expected is None:
        distinct = {(music_label(artist), music_label(title)) for _, title, artist in candidates}
        if len(distinct) > 1:
            choices = '; '.join(dict.fromkeys(f'{artist} - {title}' for _, title, artist in candidates))[:180]
            raise SourceUnavailable('Mais de uma correspondência. Escolha usando /play Artista - Música: ' + choices)
        if not candidates:
            raise SourceUnavailable('Não consegui identificar o intérprete original. Use /play Artista - Música ou envie o link exato.')
        _, title, artist = candidates[0]
        alias = requested_title_alias(text, artist)
        expected = MusicExpectation(text, artist, title, (alias,))
    elif candidates:
        # Add metadata title as an alias only after verifying the explicit performer/title.
        expected.titles.update(music_label(c[1]) for c in candidates)
    log.info('Referência de busca: intérprete=%r título=%r', expected.artist, expected.title)
    if not skip_youtube and not youtube_on_cooldown():
        source_status('YouTube', 'pesquisando')
        try:
            info = require_music_match(expected, await extract_info(f"ytsearch1:{text}"))
            info['source_name'] = 'YouTube'
            source_status('YouTube', 'áudio encontrado')
            return info
        except Exception as error:
            last_error = error
            if not record_youtube_error(error):
                source_status('YouTube', source_error(error))
    elif youtube_on_cooldown():
        source_status('YouTube', 'pausado temporariamente: autenticação exigida')
    if not skip_youtube and not youtube_on_cooldown():
        for vid, title, artist in candidates[:2]:
            try:
                info = require_music_match(expected, await extract_info('https://music.youtube.com/watch?v=' + vid))
                info['source_name'] = 'YouTube Music'
                source_status('YouTube Music', 'áudio encontrado')
                return info
            except Exception as error:
                last_error = error
                source_status('YouTube Music', source_error(error))
                if record_youtube_error(error):
                    break
    if not skip_alternates:
        for source, endpoints in [('Invidious', INVIDIOUS_URLS), ('Piped', PIPED_URLS)]:
            if not endpoints:
                source_status(source, 'não configurado')
                continue
            # Prefer the reference ID; do not repeat search against failing servers.
            vid = video_id or (candidates[0][0] if candidates else None)
            try:
                info = await alternate_youtube(text, source, vid, expected=expected)
                info['source_name'] = source
                return info
            except Exception as error:
                last_error = error
                source_status(source, source_error(error))
    for link in expected.catalog_links:
        if urlsplit(link).hostname not in ('soundcloud.com', 'www.soundcloud.com'):
            continue
        try:
            info = require_music_match(expected, await extract_info(link))
            info['source_name'] = 'SoundCloud'
            source_status('SoundCloud', 'áudio encontrado por vínculo de catálogo; ISRC não necessariamente confirmado')
            return info
        except Exception as error:
            source_status('SoundCloud', source_error(error))
    queries = []
    seen_queries = set()
    options = expected.queries() + [text, f'{expected.title} {expected.artist}', f'{expected.artist} {expected.title} official audio']
    if exact_spotify and expected.isrcs:
        options += [f'{expected.artist} {expected.title} {next(iter(sorted(expected.isrcs)))}']
    for q in options:
        key = music_label(q)
        if key not in seen_queries:
            queries.append(q)
            seen_queries.add(key)
    queries = queries[:6]
    sources = [('Audius', search_audius, queries[:3]), ('SoundCloud', search_soundcloud, queries[:3])]
    if JAMENDO_CLIENT_ID:
        sources.append(('Jamendo', search_jamendo, queries[:3]))
    if OPENVERSE_ENABLED:
        sources.append(('Openverse', search_openverse, queries[:1]))
    if ARCHIVE_AUDIO_ENABLED:
        sources.append(('Internet Archive', search_archive_audio, queries[:1]))
    info = await race_music_sources(expected, sources, timeout=15)
    if info is not None:
        return info
    if exact_spotify:
        bandcamp = next((u for u in expected.catalog_links if (urlsplit(u).hostname or '').endswith('.bandcamp.com')), None) or 'https://bandcamp.com/search?q=' + quote(expected.artist + ' ' + expected.title, safe='')
        raise SourceUnavailable('Faixa identificada no Spotify, mas sem áudio com identificação e duração compatíveis. Nenhuma substituição foi reproduzida. Bandcamp (catálogo): ' + bandcamp + ' | Para arquivos com autorização, use /musica_adicionar.') from last_error
    raise SourceUnavailable('Não encontrei áudio com intérprete e título confirmados. Nenhum cover foi reproduzido. Use /gravacao para ver a identificação e links de catálogo ou /youtube para abrir o player oficial.') from last_error


def clean_error(error):
    """Remove códigos de cor e deixa a mensagem do yt-dlp legível."""
    text = re.sub(r"\x1b\[[0-9;]*m", "", str(error))
    return text.replace("ERROR: ", "").strip()


def friendly_reason(error):
    """Traduz os erros mais comuns do yt-dlp para o usuário."""
    text = clean_error(error).lower()

    # Mensagem que o próprio bot já montou.
    if text.startswith("não achei") or text.startswith("arquivo não"):
        return clean_error(error)

    if "not a bot" in text or "sign in" in text:
        return (
            "O YouTube bloqueou o servidor do bot "
            "(pede login/cookies)."
        )
    if "javascript runtime" in text or "deno" in text:
        return (
            "Falta o Deno (runtime JavaScript) para o yt-dlp "
            "acessar o YouTube."
        )
    if "requested format is not available" in text:
        return "Nenhum formato de áudio disponível (yt-dlp desatualizado?)."
    if "private" in text or "unavailable" in text:
        return "O vídeo está privado ou indisponível."
    return None


def clean_spotify_title(title):
    """Converte o og:title do Spotify em algo bom para buscar."""
    title = re.sub(r"\s*\|\s*Spotify\s*$", "", title, flags=re.I)
    title = re.sub(
        r"\s*-\s*(song|single|album|ep)"
        r"( and lyrics)?\s*(by|from)\s*",
        " ",
        title,
        flags=re.I,
    )
    return re.sub(r"\s+", " ", title).strip()


YOUTUBE_RE = re.compile(r"(youtube\.com|youtu\.be)", re.I)

# Links que são, por si só, uma playlist/álbum inteiro.
PLAYLIST_URL_RE = re.compile(
    r"(youtube\.com/playlist\?"
    r"|soundcloud\.com/[^/\s]+/sets/"
    r"|open\.spotify\.com/(?:[\w-]+/)?(?:playlist|album)/)",
    re.I,
)


def is_playlist_url(url):
    return bool(PLAYLIST_URL_RE.search(url))


def looks_like_playlist(url):
    """Link de playlist, ou link do YouTube que traz ?list=."""
    return is_playlist_url(url) or bool(re.search(r"[?&]list=", url))


async def youtube_oembed_title(url):
    """Pega o título de um vídeo do YouTube sem passar pelo bloqueio."""
    api = (
        "https://www.youtube.com/oembed?format=json&url="
        + quote(url, safe="")
    )
    async with aiohttp.ClientSession() as session:
        async with session.get(
            api,
            timeout=aiohttp.ClientTimeout(total=10),
            headers={"User-Agent": "Mozilla/5.0"},
        ) as response:
            if response.status != 200:
                raise ValueError("Não consegui ler os dados do vídeo.")
            data = await response.json()

    title = data.get("title")
    if not title:
        raise ValueError("Não consegui identificar a música.")
    return title


def clean_video_title(title):
    """Remove '(Official Video)', '[Lyrics]' etc. do título."""
    title = re.sub(
        r"\s*[\(\[][^\)\]]*"
        r"(official|video|audio|lyrics?|clipe|hd|4k)"
        r"[^\)\]]*[\)\]]",
        "",
        title,
        flags=re.I,
    )
    return re.sub(r"\s+", " ", title).strip()


async def resolve_track(query, requester):
    query = normalize_music_query(query)
    # Arquivo da pasta de músicas (guardado como "local:nome.mp3").
    if query.startswith("local:"):
        return local_track(query[len("local:"):], requester)

    is_link = query.startswith(("http://", "https://"))

    # Busca por texto com as fontes configuradas.
    if not is_link:
        try:
            info = await search_text(query)
            return Track(info, requester)
        except Exception as search_error:
            log.error(
                "Busca por texto falhou para %r: %s",
                query,
                clean_error(search_error),
            )
            raise ValueError(
                str(search_error) if isinstance(search_error, SourceUnavailable) else (friendly_reason(search_error)
                or "Não encontrei uma versão reproduzível dessa música.")
            ) from search_error

    vid = youtube_video_id(query)
    if not YOUTUBE_AUDIO_ENABLED and (vid or YOUTUBE_RE.search(urlsplit(query).netloc)):
        raise SourceUnavailable('Extração do YouTube desativada. Use /youtube com o link para abrir o vídeo original, ou /play Artista - Música para buscar outra fonte.')
    if (urlsplit(query).hostname or '').lower().split('.')[-2:] == ['audiomack', 'com']:
        raise SourceUnavailable('Audiomack: use o player oficial; a reprodução pelo bot não está autorizada nesta configuração.')
    if (urlsplit(query).hostname or '').lower() in ('open.spotify.com', 'play.spotify.com', 'spotify.link', 'spotify.app.link'):
        track_id = spotify_track_id(query)
        if not track_id:
            raise SourceUnavailable('Envie o link completo de uma faixa: open.spotify.com/track/ID. Links encurtados devem ser abertos no Spotify primeiro.')
        expected = await spotify_expectation(track_id)
        try:
            info = await search_text(expected.request, expected=expected, skip_youtube=True, skip_alternates=True)
        except Exception as error:
            log.info('Spotify: gravação %s identificada, áudio correspondente indisponível (%s)', track_id, source_error(error))
            raise
        require_music_match(expected, info)
        match_label = spotify_match_reason(expected, info)[1]
        if not info.get('local'):
            info['query'] = 'https://open.spotify.com/track/' + track_id
        info['title'] = expected.title
        info['artist'] = expected.artist_display
        info['source_name'] = (info.get('source_name') or 'Fonte externa') + ' (' + match_label + ')'
        source_status('Spotify', 'áudio externo: ' + match_label)
        return Track(info, requester)
    if (urlsplit(query).hostname or '').endswith('.spotify.com') or urlsplit(query).hostname == 'spotify.com':
        raise SourceUnavailable('Envie um link completo de faixa do Spotify (open.spotify.com/track/ID).')
    if deezer_track_id(query):
        expected = await deezer_expectation(deezer_track_id(query))
        info = await search_text(expected.request, expected=expected, skip_youtube=True, skip_alternates=True)
        require_music_match(expected, info)
        info['query'] = query
        info['title'] = expected.title
        info['artist'] = expected.artist_display
        return Track(info, requester)
    if (urlsplit(query).hostname or '').lower() in ('deezer.com', 'www.deezer.com', 'deezer.page.link', 'link.deezer.com'):
        raise SourceUnavailable('Envie o link completo de uma faixa Deezer (deezer.com/track/ID).')
    # Links compatíveis são tentados diretamente; remove parâmetros de rádio/playlist.
    try:
        if vid and youtube_on_cooldown():
            raise ValueError('YouTube temporariamente pausado após exigir autenticação')
        info = await extract_info('https://www.youtube.com/watch?v=' + vid if vid else query)
        if vid and (info.get('id') or youtube_video_id(info.get('webpage_url') or '')) != vid:
            raise SourceUnavailable('O extrator retornou um vídeo diferente do solicitado')
        info['query'] = query
        if vid:
            info['source_name'] = 'YouTube Music' if urlsplit(query).hostname == 'music.youtube.com' else 'YouTube'
            source_status(info['source_name'], 'áudio encontrado')
        return Track(info, requester)
    except Exception as original_error:
        log.error(
            "yt-dlp falhou para %r: %s",
            query,
            clean_error(original_error),
        )

        reason = friendly_reason(original_error)
        if vid:
            record_youtube_error(original_error)

        try:
            # Preserva o ID exato antes de procurar versões em outros catálogos.
            if vid:
                for source, endpoints in [('Invidious', INVIDIOUS_URLS), ('Piped', PIPED_URLS)]:
                    if not endpoints:
                        source_status(source, 'não configurado')
                        continue
                    try:
                        info = await alternate_youtube(query, source, vid)
                        info['source_name'] = source
                        info['query'] = query
                        return Track(info, requester)
                    except Exception as error:
                        source_status(source, source_error(error))
                # Falha explícita: nunca substituir um link por outro vídeo ou remix.
                raise SourceUnavailable('O vídeo original do YouTube está indisponível nas fontes configuradas. '
                                        'Nenhuma versão alternativa foi reproduzida. '
                                        'Se desejar outra versão, use /play com o nome da música.')

            # Link de outra plataforma (ex.: Spotify): lê o título
            # da página e procura uma versão reproduzível.
            async with aiohttp.ClientSession() as session:
                async with session.get(
                    query,
                    timeout=aiohttp.ClientTimeout(total=10),
                    headers={"User-Agent": "Mozilla/5.0"},
                ) as response:
                    if response.status >= 400:
                        raise ValueError("Não foi possível abrir o link.")
                    page = await response.text(errors="ignore")

            match = re.search(
                r'<meta[^>]+property=["\']og:title["\']'
                r'[^>]+content=["\']([^"\']+)',
                page,
                re.I,
            )

            if not match:
                match = re.search(
                    r'<meta[^>]+content=["\']([^"\']+)'
                    r'["\'][^>]+property=["\']og:title["\']',
                    page,
                    re.I,
                )

            if not match:
                raise ValueError("Não consegui identificar a música.")

            title = html_module.unescape(match.group(1))

            if "spotify.com" in query:
                title = clean_spotify_title(title)

            desc = re.search(
                r'<meta[^>]+property=["\']og:description["\']'
                r'[^>]+content=["\']([^"\']+)',
                page,
                re.I,
            )
            if desc and "spotify.com" in query:
                artist = html_module.unescape(desc.group(1))
                artist = artist.split("·")[0].strip()
                if artist and artist.lower() not in title.lower():
                    title = f"{artist} {title}"

            log.info("Fallback: buscando %r", title)
            info = await search_text(title)
            info['query'] = query
            return Track(info, requester)

        except SourceUnavailable:
            raise
        except Exception as fallback_error:
            log.error(
                "Fallback falhou para %r: %s",
                query,
                clean_error(fallback_error),
            )
            raise ValueError(
                friendly_reason(fallback_error)
                or reason
                or (
                    "Não consegui reproduzir esse link. "
                    "Tente /play com o nome da música."
                )
            ) from fallback_error


# ---------------------------------------------------------------
# Playlists por link (YouTube, SoundCloud, Spotify)
# ---------------------------------------------------------------

_spotify_token = {"value": None, "expires": 0}


async def spotify_token():
    """Token de metadados da API oficial do Spotify."""
    now = time.time()
    if (
        _spotify_token["value"]
        and now < _spotify_token["expires"] - 30
    ):
        return _spotify_token["value"]

    credentials = base64.b64encode(
        f"{SPOTIFY_CLIENT_ID}:{SPOTIFY_CLIENT_SECRET}".encode()
    ).decode()

    async with aiohttp.ClientSession() as session:
        async with session.post(
            "https://accounts.spotify.com/api/token",
            data={"grant_type": "client_credentials"},
            headers={"Authorization": f"Basic {credentials}"},
            timeout=aiohttp.ClientTimeout(total=15),
        ) as response:
            if response.status != 200:
                raise ValueError(
                    "Não consegui autenticar no Spotify. "
                    "Confira o Client ID e o Client Secret."
                )
            data = await response.json()

    _spotify_token["value"] = data["access_token"]
    _spotify_token["expires"] = now + int(data.get("expires_in", 3600))
    return _spotify_token["value"]


async def spotify_expectation(track_id):
    if not (SPOTIFY_CLIENT_ID and SPOTIFY_CLIENT_SECRET):
        source_status('Spotify', 'credenciais ausentes')
        raise SourceUnavailable('Configure SPOTIFY_CLIENT_ID e SPOTIFY_CLIENT_SECRET. Nenhuma busca alternativa foi feita.')
    try:
        async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=15)) as session:
            data = await source_json(session, 'https://api.spotify.com/v1/tracks/' + track_id,
                headers={'Authorization': 'Bearer ' + await spotify_token()})
        if data.get('id') != track_id or data.get('type') != 'track':
            raise ValueError('ID da faixa divergente')
        name = str(data.get('name') or '').strip()
        artists = [str(a.get('name') or '').strip() for a in data.get('artists', []) if isinstance(a, dict)]
        artists = [a for a in artists if a]
        duration = int(data.get('duration_ms') or 0)
        if not name or not artists or duration <= 0:
            raise ValueError('Metadados incompletos')
        expected = MusicExpectation(f'{artists[0]} - {name}', artists[0], name)
        expected.spotify_exact = True
        expected.spotify_id = track_id
        expected.spotify_artists = {music_label(a) for a in artists}
        expected.artist_display = ', '.join(artists)
        expected.duration_ms = duration
        expected.isrcs = recording_isrcs(data)
        log.info('Spotify faixa=%s título=%r artistas=%r duração_ms=%s ISRC=%s', track_id, name, artists, duration, sorted(expected.isrcs))
        source_status('Spotify', 'metadados confirmados pelo ID; ISRC ' + ('disponível' if expected.isrcs else 'ausente'))
        return expected
    except Exception as error:
        detail = source_error(error)
        source_status('Spotify', 'falha na API oficial: ' + detail)
        raise SourceUnavailable('Não consegui consultar a faixa pela API oficial do Spotify (' + detail + '). Nenhuma busca por título foi feita.') from error


def find_list_by_key(node, key):
    """Procura, em qualquer nível de um JSON, uma lista com esse nome."""
    if isinstance(node, dict):
        value = node.get(key)
        if isinstance(value, list):
            return value
        for child in node.values():
            found = find_list_by_key(child, key)
            if found is not None:
                return found
    elif isinstance(node, list):
        for child in node:
            found = find_list_by_key(child, key)
            if found is not None:
                return found
    return None


async def spotify_public_playlist(spotify_id, requester):
    """Lê as faixas de uma playlist PÚBLICA pela página de incorporação.

    Não usa a API oficial (que, desde fevereiro de 2026, só entrega
    playlists do próprio usuário logado). É um método não oficial e
    pode parar de funcionar se o Spotify mudar a página.
    """
    url = f"https://open.spotify.com/embed/playlist/{spotify_id}"

    async with aiohttp.ClientSession() as session:
        async with session.get(
            url,
            timeout=aiohttp.ClientTimeout(total=15),
            headers={"User-Agent": "Mozilla/5.0"},
        ) as response:
            if response.status != 200:
                raise ValueError(
                    f"Página da playlist indisponível ({response.status})."
                )
            page = await response.text(errors="ignore")

    match = re.search(
        r'<script id="__NEXT_DATA__"[^>]*>(.*?)</script>',
        page,
        re.S,
    )
    if not match:
        raise ValueError("Formato da página do Spotify não reconhecido.")

    data = json.loads(match.group(1))
    entries = find_list_by_key(data, "trackList")
    if not entries:
        raise ValueError("Nenhuma faixa encontrada na página.")

    tracks = []
    for entry in entries:
        name = (entry.get("title") or "").strip()
        if not name:
            continue

        artist = re.sub(r"\s+", " ", entry.get("subtitle") or "").strip()
        text = f"{artist} {name}".strip()
        uri = str(entry.get('uri') or '')
        track_id = spotify_track_id(uri) or spotify_track_id(str(entry.get('url') or ''))
        raw_id = str(entry.get('id') or '')
        if not track_id and re.fullmatch(r'[A-Za-z0-9]{22}', raw_id):
            track_id = raw_id
        if not track_id:
            log.info('Spotify playlist: faixa sem ID verificável ignorada: %r', name)
            continue

        tracks.append(
            Track(
                {
                    "title": text,
                    "query": "https://open.spotify.com/track/" + track_id,
                    "uploader": artist,
                    "duration": int(entry.get("duration") or 0) // 1000,
                },
                requester,
            )
        )

    return tracks[:MAX_PLAYLIST_TRACKS]


async def expand_spotify(url, requester):
    match = re.search(
        r"spotify\.com/(?:[\w-]+/)?(playlist|album)/([A-Za-z0-9]+)",
        url,
    )
    if not match:
        raise ValueError("Link do Spotify não reconhecido.")

    kind, spotify_id = match.groups()

    # Playlists: página pública (a API oficial não serve para bots).
    if kind == "playlist":
        try:
            tracks = await spotify_public_playlist(spotify_id, requester)
        except Exception as error:
            log.error(
                "Leitura da playlist do Spotify falhou: %s",
                clean_error(error),
            )
            raise ValueError(
                "Não consegui ler essa playlist do Spotify. Ela precisa "
                "ser pública. Como alternativa, copie os links das "
                "faixas e use /adicionar_varios."
            ) from error

        if not tracks:
            raise ValueError("Nenhuma faixa encontrada nessa playlist.")
        return tracks, "Playlist do Spotify"

    # Álbuns: API oficial (precisa de Client ID e Client Secret).
    if not (SPOTIFY_CLIENT_ID and SPOTIFY_CLIENT_SECRET):
        raise ValueError(
            "Para álbuns do Spotify, configure SPOTIFY_CLIENT_ID e "
            "SPOTIFY_CLIENT_SECRET nas variáveis do bot."
        )

    headers = {"Authorization": f"Bearer {await spotify_token()}"}
    api = f"https://api.spotify.com/v1/albums/{spotify_id}/tracks?limit=50"

    tracks = []

    async with aiohttp.ClientSession() as session:
        while api and len(tracks) < MAX_PLAYLIST_TRACKS:
            async with session.get(
                api,
                headers=headers,
                timeout=aiohttp.ClientTimeout(total=15),
            ) as response:
                if response.status != 200:
                    body = (await response.text())[:200]
                    log.error(
                        "Spotify álbum falhou (%s): %s",
                        response.status,
                        body,
                    )
                    raise ValueError(
                        f"O Spotify não liberou esse álbum "
                        f"({response.status})."
                    )
                data = await response.json()

            for item in data.get("items", []):
                if not item or not item.get("name"):
                    continue

                track_id = str(item.get('id') or '')
                if not re.fullmatch(r'[A-Za-z0-9]{22}', track_id):
                    continue
                artist = (item.get("artists") or [{}])[0].get("name", "")
                text = f"{artist} {item['name']}".strip()
                tracks.append(
                    Track(
                        {
                            "title": text,
                            "query": "https://open.spotify.com/track/" + track_id,
                            "uploader": artist,
                            "duration": (
                                (item.get("duration_ms") or 0) // 1000
                            ),
                        },
                        requester,
                    )
                )

            api = data.get("next")

    if not tracks:
        raise ValueError("Nenhuma faixa encontrada nesse álbum.")

    return tracks[:MAX_PLAYLIST_TRACKS], "Álbum do Spotify"


async def expand_playlist(url, requester):
    """Transforma um link de playlist em faixas (carregadas depois)."""
    if "spotify.com" in url:
        return await expand_spotify(url, requester)

    is_youtube = bool(YOUTUBE_RE.search(url))
    if is_youtube and not YOUTUBE_AUDIO_ENABLED:
        raise SourceUnavailable("Extração de playlists do YouTube desativada. Abra a playlist no player oficial.")

    if is_youtube:
        match = re.search(r"[?&]list=([\w-]+)", url)
        if match:
            url = f"https://www.youtube.com/playlist?list={match.group(1)}"

    loop = asyncio.get_running_loop()

    def extract():
        options = {
            **YDL_OPTIONS,
            "noplaylist": False,
            "extract_flat": "in_playlist",
            "playlistend": MAX_PLAYLIST_TRACKS,
        }
        with yt_dlp.YoutubeDL(options) as ydl:
            return ydl.extract_info(url, download=False)

    info = await loop.run_in_executor(None, extract)
    entries = [entry for entry in (info or {}).get("entries") or [] if entry]

    tracks = []
    for entry in entries:
        title = entry.get("title") or "Faixa"
        if title.startswith("[") and (
            "private" in title.lower() or "deleted" in title.lower()
        ):
            continue

        link = entry.get("url") or entry.get("webpage_url")
        if not link or not link.startswith("http"):
            if is_youtube and entry.get("id"):
                link = f"https://www.youtube.com/watch?v={entry['id']}"
            else:
                continue

        tracks.append(
            Track(
                {
                    "title": title,
                    "webpage_url": link,
                    "query": link,
                    "duration": entry.get("duration"),
                    "uploader": (
                        entry.get("uploader") or entry.get("channel")
                    ),
                },
                requester,
            )
        )

    if not tracks:
        raise ValueError("Nenhuma faixa encontrada nessa playlist.")

    return tracks[:MAX_PLAYLIST_TRACKS], (info or {}).get("title")


async def tracks_from_lines(lines, requester):
    """Lê vários links/nomes (um por linha) e devolve as faixas."""
    tracks = []
    notes = []

    for raw in lines:
        line = raw.strip()
        if not line:
            continue

        if line.startswith(("http://", "https://")):
            if is_playlist_url(line):
                try:
                    found, _ = await expand_playlist(line, requester)
                    tracks.extend(found)
                except Exception as error:
                    notes.append(
                        f"{line[:50]}: "
                        f"{(friendly_reason(error) or clean_error(error))[:100]}"
                    )
            else:
                tracks.append(
                    Track({"title": line[:80], "query": line}, requester)
                )
        else:
            tracks.append(
                Track({"title": line[:80], "query": line}, requester)
            )

        if len(tracks) >= MAX_QUEUE:
            break

    return tracks, notes


def add_tracks(player, tracks):
    """Coloca faixas na fila respeitando o limite. Retorna (ok, fora)."""
    free = max(MAX_QUEUE - len(player.queue), 0)
    accepted = tracks[:free]
    player.queue.extend(accepted)
    return len(accepted), len(tracks) - len(accepted)


async def kick(player):
    """Começa a tocar se estiver parado e atualiza o painel."""
    await play_next(player)
    await update_panel(player)


async def add_playlist_link(interaction, player, link):
    try:
        tracks, title = await expand_playlist(link, interaction.user)
    except Exception as error:
        log.error(
            "Falha ao carregar playlist %r: %s",
            link,
            clean_error(error),
        )
        reason = friendly_reason(error) or clean_error(error)[:250]
        await interaction.followup.send(
            f"Não consegui carregar a playlist: {reason}"
        )
        return

    added, skipped = add_tracks(player, tracks)

    message = f"📃 **{title or 'Playlist'}**: {added} faixas adicionadas à fila."
    if skipped:
        message += (
            f" ({skipped} ficaram de fora: limite de {MAX_QUEUE} na fila.)"
        )

    await interaction.followup.send(message)
    await kick(player)


def track_query(track):
    return track.query or track.url or track.title


# ---------------------------------------------------------------
# Rodízio de playlists (uma playlist depois da outra)
# ---------------------------------------------------------------

def tracks_to_items(tracks):
    """Guarda só os dados da faixa; o áudio é buscado na hora de tocar."""
    return [
        {
            "title": track.title,
            "query": track.query,
            "uploader": track.artist,
            "duration": track.duration,
        }
        for track in tracks
    ]


def add_block(player, link, title, requester, tracks):
    player.block_counter += 1
    block = PlaylistBlock(
        player.block_counter,
        link,
        title,
        requester,
        tracks_to_items(tracks),
    )
    player.blocks.append(block)
    return block


def remove_block(player, block_id):
    """Remove uma playlist do rodízio, ajustando a posição atual."""
    for index, block in enumerate(player.blocks):
        if block.id == block_id:
            del player.blocks[index]

            if index < player.block_index:
                player.block_index -= 1
            elif index == player.block_index:
                player.block_pos = 0

            return block
    return None


def clear_rotation(player):
    player.blocks.clear()
    player.block_index = 0
    player.block_pos = 0


def next_rotation_track(player):
    """Próxima faixa do rodízio, ou None se não houver mais."""
    if not player.blocks:
        return None

    wrapped = False

    while True:
        if player.block_index >= len(player.blocks):
            if not player.rotation_loop or wrapped:
                return None
            player.block_index = 0
            player.block_pos = 0
            wrapped = True

        block = player.blocks[player.block_index]

        if player.block_pos < len(block.items):
            data = dict(block.items[player.block_pos])
            data["block_id"] = block.id
            player.block_pos += 1
            return Track(data, block.requester)

        # Acabou esta playlist: passa para a próxima.
        player.block_index += 1
        player.block_pos = 0


def can_edit_block(interaction, block):
    """Quem adicionou a playlist ou quem tem 'Gerenciar Servidor'."""
    perms = getattr(interaction.user, "guild_permissions", None)
    return block.requester.id == interaction.user.id or bool(
        perms and perms.manage_guild
    )


def blocks_embed(player, selected=None):
    embed = discord.Embed(
        title="📋 Playlists do rodízio",
        color=discord.Color.from_rgb(119, 86, 255),
    )

    if not player.blocks:
        embed.description = (
            "Nenhuma playlist no rodízio.\n"
            "Adicione com `/playduspika`."
        )
    else:
        playing_id = (
            getattr(player.current, "block_id", None)
            if player.current
            else None
        )

        lines = []
        for number, block in enumerate(player.blocks, 1):
            marker = "👉 " if block.id == selected else ""
            title = discord.utils.escape_markdown(block.title)[:60]
            line = (
                f"{marker}**{number}.** [{title}](<{block.link}>) "
                f"— {len(block.items)} faixas • {block.requester.mention}"
            )
            if block.id == playing_id:
                line += "\n      ▶ tocando agora"
            lines.append(line)

        embed.description = "\n".join(lines)[:4000]

    embed.set_footer(
        text=(
            "Depois da última playlist: "
            + (
                "volta para a primeira"
                if player.rotation_loop
                else "para de tocar o rodízio"
            )
        )
    )

    return embed


# ---------------------------------------------------------------
# Playlists salvas pelo bot (SQLite)
# ---------------------------------------------------------------

def db():
    con = sqlite3.connect(DB_PATH)
    con.execute(
        "CREATE TABLE IF NOT EXISTS playlists ("
        "id INTEGER PRIMARY KEY AUTOINCREMENT, "
        "guild_id INTEGER NOT NULL, "
        "name TEXT NOT NULL COLLATE NOCASE, "
        "owner_id INTEGER NOT NULL, "
        "UNIQUE(guild_id, name))"
    )
    con.execute(
        "CREATE TABLE IF NOT EXISTS playlist_items ("
        "playlist_id INTEGER NOT NULL, "
        "position INTEGER NOT NULL, "
        "title TEXT, "
        "query TEXT NOT NULL)"
    )
    return con


def add_to_playlist(guild_id, name, owner_id, items):
    """Cria a playlist (ou adiciona nela). Retorna (criada, total, novas)."""
    con = db()
    try:
        row = con.execute(
            "SELECT id FROM playlists WHERE guild_id=? AND name=?",
            (guild_id, name),
        ).fetchone()

        created = row is None
        if created:
            cursor = con.execute(
                "INSERT INTO playlists (guild_id, name, owner_id) "
                "VALUES (?, ?, ?)",
                (guild_id, name, owner_id),
            )
            playlist_id = cursor.lastrowid
        else:
            playlist_id = row[0]

        last = con.execute(
            "SELECT COALESCE(MAX(position), 0) FROM playlist_items "
            "WHERE playlist_id=?",
            (playlist_id,),
        ).fetchone()[0]
        count = con.execute(
            "SELECT COUNT(*) FROM playlist_items WHERE playlist_id=?",
            (playlist_id,),
        ).fetchone()[0]

        items = items[: max(MAX_SAVED_TRACKS - count, 0)]

        for index, (title, query) in enumerate(items, 1):
            con.execute(
                "INSERT INTO playlist_items "
                "(playlist_id, position, title, query) "
                "VALUES (?, ?, ?, ?)",
                (playlist_id, last + index, title, query),
            )

        con.commit()
        return created, count + len(items), len(items)
    finally:
        con.close()


def get_playlist(guild_id, name):
    con = db()
    try:
        return con.execute(
            "SELECT id, name, owner_id FROM playlists "
            "WHERE guild_id=? AND name=?",
            (guild_id, name),
        ).fetchone()
    finally:
        con.close()


def get_items(playlist_id):
    con = db()
    try:
        return con.execute(
            "SELECT title, query FROM playlist_items "
            "WHERE playlist_id=? ORDER BY position",
            (playlist_id,),
        ).fetchall()
    finally:
        con.close()


def list_playlists(guild_id):
    con = db()
    try:
        return con.execute(
            "SELECT p.name, COUNT(i.playlist_id), p.owner_id "
            "FROM playlists p "
            "LEFT JOIN playlist_items i ON i.playlist_id = p.id "
            "WHERE p.guild_id=? GROUP BY p.id ORDER BY p.name",
            (guild_id,),
        ).fetchall()
    finally:
        con.close()


def remove_playlist_item(playlist_id, number):
    """Remove a faixa de número `number` (1, 2, 3...). Retorna o título."""
    con = db()
    try:
        rows = con.execute(
            "SELECT rowid, title FROM playlist_items "
            "WHERE playlist_id=? ORDER BY position",
            (playlist_id,),
        ).fetchall()

        if not 1 <= number <= len(rows):
            return None

        con.execute(
            "DELETE FROM playlist_items WHERE rowid=?",
            (rows[number - 1][0],),
        )
        con.commit()
        return rows[number - 1][1]
    finally:
        con.close()


def delete_playlist(playlist_id):
    con = db()
    try:
        con.execute(
            "DELETE FROM playlist_items WHERE playlist_id=?",
            (playlist_id,),
        )
        con.execute("DELETE FROM playlists WHERE id=?", (playlist_id,))
        con.commit()
    finally:
        con.close()


def can_manage(interaction, owner_id):
    """Quem criou a playlist ou quem tem 'Gerenciar Servidor'."""
    perms = getattr(interaction.user, "guild_permissions", None)
    return interaction.user.id == owner_id or bool(
        perms and perms.manage_guild
    )


def saved_message(name, created, total, added):
    action = "criada" if created else "atualizada"
    if added == 0:
        return (
            f"Playlist **{name}** {action}, mas nenhuma faixa foi "
            f"adicionada (limite de {MAX_SAVED_TRACKS} faixas)."
        )
    return (
        f"✅ Playlist **{name}** {action}: +{added} faixas "
        f"(total: {total})."
    )


# ---------------------------------------------------------------
# Painel e reprodução
# ---------------------------------------------------------------

def make_embed(player):
    embed = discord.Embed(
        title="🐱 NEKO MUSIC",
        color=discord.Color.from_rgb(119, 86, 255),
    )

    if player.current:
        track = player.current
        title = discord.utils.escape_markdown(track.title)

        if track.url:
            embed.description = f"🎵 **[{title}]({track.url})**"
        else:
            embed.description = f"🎵 **{title}**"

        embed.add_field(
            name="🎤 Artista",
            value=track.artist[:100],
            inline=True,
        )
        embed.add_field(
            name="⏱️ Duração",
            value=format_time(track.duration),
            inline=True,
        )
        embed.add_field(
            name="👤 Pedido por",
            value=track.requester.mention,
            inline=True,
        )

        if track.source_name:
            embed.add_field(name="🔊 Fonte", value=str(track.source_name)[:100], inline=True)
        if track.license_url:
            embed.add_field(name="Licença", value=f"[Termos e atribuição]({track.license_url})", inline=False)
        if track.thumbnail:
            embed.set_thumbnail(url=track.thumbnail)
    else:
        embed.description = "Nenhuma música está tocando."

    footer = (
        f"Volume: {int(player.volume * 100)}% | "
        f"Loop: {'Ligado' if player.loop else 'Desligado'} | "
        f"Fila: {len(player.queue)}"
    )
    if player.blocks:
        footer += f" | Playlists: {len(player.blocks)}"

    embed.set_footer(text=footer)

    return embed


async def update_panel(player):
    if not player.channel:
        return

    view = MusicPanel(player)
    embed = make_embed(player)

    try:
        if player.panel:
            await player.panel.edit(embed=embed, view=view)
        else:
            player.panel = await player.channel.send(
                embed=embed,
                view=view,
            )
    except discord.HTTPException:
        player.panel = None


async def play_next(player):
    async with player.lock:
        failures = 0

        while True:
            if not player.voice or not player.voice.is_connected():
                return

            if player.voice.is_playing() or player.voice.is_paused():
                return

            if not await voice_ready(player.voice):
                if player.channel:
                    await player.channel.send("A criptografia da conexão de voz ainda não está pronta. Reconecte o Neko.")
                return

            if player.loop and player.current:
                track = player.current
            elif player.queue:
                track = player.queue.popleft()
                player.current = track
            else:
                # Fila normal vazia: segue o rodízio de playlists.
                track = next_rotation_track(player)
                if track is None:
                    player.current = None
                    await update_panel(player)
                    return
                player.current = track

            try:
                # Faixas de playlist são resolvidas só agora.
                await track.ensure_stream()
                source = create_audio_source(track.stream, player.audio_mode, player.volume,
                                             "faixa local" if track.local else "faixa externa",
                                             local=track.local)
                break
            except Exception as error:
                log.error(
                    "Não consegui carregar %r: %s",
                    track.title,
                    clean_error(error),
                )
                player.current = None
                failures += 1

                if player.channel:
                    reason = (
                        friendly_reason(error) or clean_error(error)
                    )[:200]
                    try:
                        await player.channel.send(
                            f"⚠️ Pulei **{track.title[:80]}**: {reason}"
                        )
                    except discord.HTTPException:
                        pass

                if failures >= MAX_CONSECUTIVE_FAILURES:
                    if player.channel:
                        try:
                            await player.channel.send(
                                "⚠️ Muitas faixas seguidas falharam, "
                                "então parei por aqui. Tente de novo "
                                "com /play."
                            )
                        except discord.HTTPException:
                            pass
                    await update_panel(player)
                    return

        log.info("Iniciando faixa: modo=%s volume=%.2f voz_conectada=%s",
                 player.audio_mode, player.volume, player.voice.is_connected())

        voice = player.voice
        start_sent, start_failed = voice_snapshot(voice)

        def after_play(error):
            sent, failed = voice_snapshot(voice)
            log.info("UDP faixa: enviados_ao_socket=%d falhas=%d", sent-start_sent, failed-start_failed)
            if not source.frames:
                log.warning("Faixa terminou sem frames de áudio. Confira FFmpeg.")
                player.loop = False
            if error:
                log.error("Erro na reprodução: %s", error)
            log.info("Callback de voz: modo=%s frames_lidos=%d erro=%s",
                     source.mode, source.frames, type(error).__name__ if error else "nenhum")
            asyncio.run_coroutine_threadsafe(play_next(player), bot.loop)

        try:
            player.voice.play(source, after=after_play)
            if track.license_url and player.channel:
                try:
                    await player.channel.send(
                        f"🎵 {track.title[:150]} — {track.artist[:150]}\nFonte: {track.url}\nLicença: {track.license_url}",
                        allowed_mentions=discord.AllowedMentions.none(),
                    )
                except discord.HTTPException:
                    pass
        except Exception:
            source.cleanup()
            player.current = None
            player.loop = False
            log.exception("Falha ao iniciar transmissão de voz")
            if player.channel:
                await player.channel.send("Não consegui iniciar o áudio. Veja os logs e teste /teste_audio.")
        await update_panel(player)


async def connect_voice(interaction):
    if not interaction.user.voice:
        await interaction.followup.send(
            "Entre em um canal de voz primeiro.",
            ephemeral=True,
        )
        return None

    if interaction.guild and is_lavalink_voice(interaction.guild.voice_client):
        await interaction.followup.send("O modo Lavalink está ativo. Use /parar para voltar ao modo normal.", ephemeral=True)
        return None
    player = get_player(interaction.guild_id)
    channel = interaction.user.voice.channel

    if player.voice and player.voice.is_connected():
        if player.voice.channel != channel:
            await player.voice.move_to(channel)
    else:
        player.voice = await channel.connect(cls=NekoVoiceClient, self_mute=False, self_deaf=True)

    player.channel = interaction.channel
    log_voice_state(player.voice, "conectada")
    if not await voice_ready(player.voice):
        await interaction.followup.send("A sessão de voz ainda não está pronta. Confira DAVE nos logs e tente novamente.", ephemeral=True)
        return None
    return player


# ---------------------------------------------------------------
# Janelas (modais) para vários links, salvar e substituir playlists
# ---------------------------------------------------------------

class MultiAddModal(discord.ui.Modal, title="Adicionar várias músicas"):
    linhas = discord.ui.TextInput(
        label="Um link ou nome de música por linha",
        style=discord.TextStyle.paragraph,
        placeholder=(
            "https://youtu.be/...\n"
            "https://soundcloud.com/...\n"
            "nome da música\n"
            "(também aceita link de playlist)"
        ),
        max_length=4000,
        required=True,
    )

    async def on_submit(self, interaction: discord.Interaction):
        await interaction.response.defer(thinking=True, ephemeral=True)

        player = await connect_voice(interaction)
        if not player:
            return

        tracks, notes = await tracks_from_lines(
            str(self.linhas).splitlines(),
            interaction.user,
        )

        if not tracks:
            await interaction.followup.send(
                "Não encontrei nenhum link ou nome válido.",
                ephemeral=True,
            )
            return

        added, skipped = add_tracks(player, tracks)

        message = f"➕ {added} faixas adicionadas à fila."
        if skipped:
            message += f" ({skipped} ficaram de fora: fila cheia.)"
        if notes:
            message += "\n⚠️ " + "\n⚠️ ".join(notes[:5])

        await interaction.followup.send(message[:1900], ephemeral=True)
        await kick(player)


class SaveQueueModal(discord.ui.Modal, title="Salvar fila como playlist"):
    nome = discord.ui.TextInput(
        label="Nome da playlist",
        max_length=50,
        required=True,
    )

    def __init__(self, player):
        super().__init__()
        self.player = player

    async def on_submit(self, interaction: discord.Interaction):
        await interaction.response.defer(ephemeral=True)

        tracks = (
            [self.player.current] if self.player.current else []
        ) + list(self.player.queue)

        if not tracks:
            await interaction.followup.send(
                "Não há músicas para salvar.",
                ephemeral=True,
            )
            return

        items = [(t.title, track_query(t)) for t in tracks]
        name = str(self.nome).strip()

        created, total, added = add_to_playlist(
            interaction.guild_id,
            name,
            interaction.user.id,
            items,
        )
        await interaction.followup.send(
            saved_message(name, created, total, added),
            ephemeral=True,
        )


class CreateListModal(discord.ui.Modal, title="Criar / adicionar à playlist"):
    linhas = discord.ui.TextInput(
        label="Um link ou nome de música por linha",
        style=discord.TextStyle.paragraph,
        placeholder=(
            "https://youtu.be/...\n"
            "nome da música\n"
            "(também aceita link de playlist)"
        ),
        max_length=4000,
        required=True,
    )

    def __init__(self, nome):
        super().__init__()
        self.nome = nome

    async def on_submit(self, interaction: discord.Interaction):
        await interaction.response.defer(ephemeral=True)

        tracks, notes = await tracks_from_lines(
            str(self.linhas).splitlines(),
            interaction.user,
        )

        if not tracks:
            await interaction.followup.send(
                "Não encontrei nenhum link ou nome válido.",
                ephemeral=True,
            )
            return

        items = [(t.title, track_query(t)) for t in tracks]
        created, total, added = add_to_playlist(
            interaction.guild_id,
            self.nome,
            interaction.user.id,
            items,
        )

        message = saved_message(self.nome, created, total, added)
        if notes:
            message += "\n⚠️ " + "\n⚠️ ".join(notes[:5])

        await interaction.followup.send(message[:1900], ephemeral=True)


class ReplaceModal(discord.ui.Modal, title="Substituir playlist"):
    link = discord.ui.TextInput(
        label="Link da nova playlist",
        placeholder="https://...",
        max_length=500,
        required=True,
    )

    def __init__(self, player, block_id):
        super().__init__()
        self.player = player
        self.block_id = block_id

    async def on_submit(self, interaction: discord.Interaction):
        await interaction.response.defer(ephemeral=True)

        block = next(
            (b for b in self.player.blocks if b.id == self.block_id),
            None,
        )
        if not block:
            await interaction.followup.send(
                "Essa playlist já foi removida do rodízio.",
                ephemeral=True,
            )
            return

        link = str(self.link).strip()
        if not link.startswith(("http://", "https://")) or (
            not looks_like_playlist(link)
        ):
            await interaction.followup.send(
                "Esse link não parece ser de uma playlist.",
                ephemeral=True,
            )
            return

        try:
            tracks, title = await expand_playlist(link, interaction.user)
        except Exception as error:
            log.error(
                "Falha ao substituir playlist %r: %s",
                link,
                clean_error(error),
            )
            reason = friendly_reason(error) or clean_error(error)[:250]
            await interaction.followup.send(
                f"Não consegui carregar a nova playlist: {reason}",
                ephemeral=True,
            )
            return

        block.link = link
        block.title = title or "Playlist"
        block.items = tracks_to_items(tracks)
        block.requester = interaction.user

        # Se era a playlist da vez, a nova começa do início
        # (a música atual termina normalmente).
        if (
            block in self.player.blocks
            and self.player.blocks.index(block) == self.player.block_index
        ):
            self.player.block_pos = 0

        try:
            await interaction.edit_original_response(
                embed=blocks_embed(self.player, block.id),
                view=RotationView(self.player, block.id),
            )
        except discord.HTTPException:
            pass

        await interaction.followup.send(
            f"🔄 Playlist substituída por **{block.title}** "
            f"({len(block.items)} faixas).",
            ephemeral=True,
        )
        await update_panel(self.player)


class RotationView(discord.ui.View):
    """Lista das playlists do rodízio, com remover/substituir."""

    def __init__(self, player, selected=None):
        super().__init__(timeout=300)
        self.player = player
        self.selected = selected

        if player.blocks:
            options = [
                discord.SelectOption(
                    label=f"{number}. {block.title}"[:100],
                    value=str(block.id),
                    default=(block.id == selected),
                )
                for number, block in enumerate(player.blocks, 1)
            ]
            select = discord.ui.Select(
                placeholder="Escolha uma playlist...",
                options=options,
                row=0,
            )
            select.callback = self.on_select
            self.add_item(select)

    def get_block(self):
        for block in self.player.blocks:
            if block.id == self.selected:
                return block
        return None

    async def on_select(self, interaction: discord.Interaction):
        selected = int(interaction.data["values"][0])
        await interaction.response.edit_message(
            embed=blocks_embed(self.player, selected),
            view=RotationView(self.player, selected),
        )

    @discord.ui.button(
        label="🗑 Remover",
        style=discord.ButtonStyle.danger,
        row=1,
    )
    async def remove_selected(self, interaction, button):
        block = self.get_block()
        if not block:
            await interaction.response.send_message(
                "Escolha uma playlist na lista primeiro.",
                ephemeral=True,
            )
            return

        if not can_edit_block(interaction, block):
            await interaction.response.send_message(
                "Só quem adicionou a playlist (ou quem tem Gerenciar "
                "Servidor) pode remover.",
                ephemeral=True,
            )
            return

        remove_block(self.player, block.id)

        await interaction.response.edit_message(
            embed=blocks_embed(self.player),
            view=RotationView(self.player),
        )
        await update_panel(self.player)

    @discord.ui.button(
        label="🔄 Substituir",
        style=discord.ButtonStyle.primary,
        row=1,
    )
    async def replace_selected(self, interaction, button):
        block = self.get_block()
        if not block:
            await interaction.response.send_message(
                "Escolha uma playlist na lista primeiro.",
                ephemeral=True,
            )
            return

        if not can_edit_block(interaction, block):
            await interaction.response.send_message(
                "Só quem adicionou a playlist (ou quem tem Gerenciar "
                "Servidor) pode substituir.",
                ephemeral=True,
            )
            return

        await interaction.response.send_modal(
            ReplaceModal(self.player, block.id)
        )

    @discord.ui.button(
        label="🔁 Rodízio",
        style=discord.ButtonStyle.secondary,
        row=1,
    )
    async def toggle_rotation(self, interaction, button):
        self.player.rotation_loop = not self.player.rotation_loop

        await interaction.response.edit_message(
            embed=blocks_embed(self.player, self.selected),
            view=RotationView(self.player, self.selected),
        )

    @discord.ui.button(
        label="🔃 Atualizar",
        style=discord.ButtonStyle.secondary,
        row=1,
    )
    async def refresh_list(self, interaction, button):
        await interaction.response.edit_message(
            embed=blocks_embed(self.player, self.selected),
            view=RotationView(self.player, self.selected),
        )


class MusicPanel(discord.ui.View):
    def __init__(self, player):
        super().__init__(timeout=None)
        self.player = player

    @discord.ui.button(
        label="🔉 Volume -",
        style=discord.ButtonStyle.secondary,
        row=0,
    )
    async def volume_down(self, interaction, button):
        p = self.player
        p.volume = max(0.0, p.volume - 0.1)

        active_source = p.voice.source if p.voice else None
        delayed = bool(active_source and active_source.is_opus())
        if active_source and not delayed:
            active_source.volume = p.volume

        await interaction.response.send_message(
            f"Volume: {int(p.volume * 100)}%" + (" (aplica na próxima faixa em Opus)" if delayed else ""),
            ephemeral=True,
        )
        await update_panel(p)

    @discord.ui.button(
        label="⏮ Anterior",
        style=discord.ButtonStyle.secondary,
        row=0,
    )
    async def previous(self, interaction, button):
        p = self.player

        if p.current:
            p.queue.appendleft(p.current)
            if p.voice:
                p.voice.stop()

        await interaction.response.send_message(
            "Voltando à faixa anterior disponível.",
            ephemeral=True,
        )

    @discord.ui.button(
        label="⏯ Pausar/Continuar",
        style=discord.ButtonStyle.primary,
        row=0,
    )
    async def pause(self, interaction, button):
        p = self.player

        if not p.voice:
            await interaction.response.send_message(
                "O bot não está conectado.",
                ephemeral=True,
            )
            return

        if p.voice.is_playing():
            p.voice.pause()
            message = "Reprodução pausada."
        elif p.voice.is_paused():
            p.voice.resume()
            message = "Reprodução retomada."
        else:
            message = "Nenhuma música está tocando."

        await interaction.response.send_message(
            message,
            ephemeral=True,
        )

    @discord.ui.button(
        label="⏭ Pular",
        style=discord.ButtonStyle.secondary,
        row=0,
    )
    async def skip(self, interaction, button):
        p = self.player

        if p.voice and (
            p.voice.is_playing() or p.voice.is_paused()
        ):
            p.voice.stop()
            message = "Pulando faixa."
        else:
            message = "Nenhuma música está tocando."

        await interaction.response.send_message(
            message,
            ephemeral=True,
        )

    @discord.ui.button(
        label="🔊 Volume +",
        style=discord.ButtonStyle.secondary,
        row=0,
    )
    async def volume_up(self, interaction, button):
        p = self.player
        p.volume = min(1.0, p.volume + 0.1)

        active_source = p.voice.source if p.voice else None
        delayed = bool(active_source and active_source.is_opus())
        if active_source and not delayed:
            active_source.volume = p.volume

        await interaction.response.send_message(
            f"Volume: {int(p.volume * 100)}%" + (" (aplica na próxima faixa em Opus)" if delayed else ""),
            ephemeral=True,
        )
        await update_panel(p)

    @discord.ui.button(
        label="🔀 Embaralhar",
        style=discord.ButtonStyle.secondary,
        row=1,
    )
    async def shuffle(self, interaction, button):
        p = self.player
        p.shuffle = not p.shuffle

        if p.shuffle:
            tracks = list(p.queue)
            random.shuffle(tracks)
            p.queue = deque(tracks)

        await interaction.response.send_message(
            f"Embaralhamento {'ativado' if p.shuffle else 'desativado'}.",
            ephemeral=True,
        )
        await update_panel(p)

    @discord.ui.button(
        label="🔁 Repetir",
        style=discord.ButtonStyle.secondary,
        row=1,
    )
    async def repeat(self, interaction, button):
        p = self.player
        p.loop = not p.loop

        await interaction.response.send_message(
            f"Repetição {'ativada' if p.loop else 'desativada'}.",
            ephemeral=True,
        )
        await update_panel(p)

    @discord.ui.button(
        label="⏹ Parar",
        style=discord.ButtonStyle.danger,
        row=1,
    )
    async def stop_music(self, interaction, button):
        p = self.player
        p.queue.clear()
        clear_rotation(p)
        p.loop = False
        p.current = None

        if p.voice:
            p.voice.stop()

        await interaction.response.send_message(
            "Reprodução parada, fila e rodízio limpos.",
            ephemeral=True,
        )
        await update_panel(p)

    @discord.ui.button(
        label="▶ AutoPlay",
        style=discord.ButtonStyle.secondary,
        row=1,
    )
    async def autoplay(self, interaction, button):
        p = self.player
        p.autoplay = not p.autoplay

        await interaction.response.send_message(
            f"AutoPlay {'ativado' if p.autoplay else 'desativado'}. "
            "A busca automática de recomendações ainda precisa "
            "de uma fonte específica.",
            ephemeral=True,
        )

    @discord.ui.button(
        label="📃 Fila",
        style=discord.ButtonStyle.secondary,
        row=1,
    )
    async def show_queue(self, interaction, button):
        p = self.player

        if not p.queue:
            message = "A fila está vazia."
        else:
            message = "\n".join(
                f"{i}. {track.title[:80]} "
                f"({format_time(track.duration)})"
                for i, track in enumerate(
                    list(p.queue)[:15], 1
                )
            )

        await interaction.response.send_message(
            message[:1900],
            ephemeral=True,
        )

    @discord.ui.button(
        label="🗑 Limpar fila",
        style=discord.ButtonStyle.danger,
        row=2,
    )
    async def clear_queue(self, interaction, button):
        p = self.player
        removed = len(p.queue)
        p.queue.clear()

        await interaction.response.send_message(
            f"Fila limpa ({removed} faixas removidas). "
            "A música atual e o rodízio de playlists continuam.",
            ephemeral=True,
        )
        await update_panel(p)

    @discord.ui.button(
        label="➕ Adicionar várias",
        style=discord.ButtonStyle.success,
        row=2,
    )
    async def add_many(self, interaction, button):
        await interaction.response.send_modal(MultiAddModal())

    @discord.ui.button(
        label="💾 Salvar fila",
        style=discord.ButtonStyle.secondary,
        row=2,
    )
    async def save_queue(self, interaction, button):
        await interaction.response.send_modal(
            SaveQueueModal(self.player)
        )

    @discord.ui.button(
        label="📋 Playlists",
        style=discord.ButtonStyle.primary,
        row=2,
    )
    async def show_rotation(self, interaction, button):
        await interaction.response.send_message(
            embed=blocks_embed(self.player),
            view=RotationView(self.player),
            ephemeral=True,
        )


@bot.event
async def on_ready():
    try:
        synced = await bot.tree.sync()
        log.info("Neko conectado: %s", bot.user)
        log.info("%s comandos sincronizados.", len(synced))
        log.info("yt-dlp versão: %s", yt_dlp.version.__version__)
        log.info("Neko revisão áudio: Opus recodificado + diagnóstico UDP/DAVE v2")
        log.info("Fontes: Invidious=%d Piped=%d Audius=%s Jamendo=%s Spotify=%s YouTubeMusic=%s cookies=%s",
                 len(INVIDIOUS_URLS), len(PIPED_URLS), 'chave configurada' if AUDIUS_API_KEY else 'público',
                 bool(JAMENDO_CLIENT_ID), bool(SPOTIFY_CLIENT_ID and SPOTIFY_CLIENT_SECRET),
                 YT_MUSIC_SEARCH and YTMusic is not None, False)
        log.info("Diagnóstico voz: discord.py=%s davey=%s PyNaCl=%s opus_carregado=%s modo=%s",
                 discord.__version__, package_version("davey"), package_version("PyNaCl"),
                 discord.opus.is_loaded(), AUDIO_MODE)
    except Exception:
        log.exception("Erro ao sincronizar comandos.")


@bot.tree.command(name="fontes", description="Mostra a configuração e último resultado das fontes de música.")
async def sources_command(interaction: discord.Interaction):
    configured = {
        'YouTube': ('extração ativada' if YOUTUBE_AUDIO_ENABLED else 'extração desativada; /youtube'),
        'YouTube Music': 'busca de metadados ativa' if YOUTUBE_AUDIO_ENABLED and YT_MUSIC_SEARCH and YTMusic is not None else 'desativado',
        'MusicBrainz': 'metadados e ISRC' if MUSICBRAINZ_ENABLED else 'desativado',
        'Apple / iTunes': 'metadados multilíngues e links' if ITUNES_METADATA_ENABLED else 'desativado',
        'Bandcamp': 'links de catálogo; sem retransmissão',
        'Audiomack': 'catálogo configurado' if AUDIOMACK_CONSUMER_KEY and AUDIOMACK_CONSUMER_SECRET else 'catálogo opcional; sem credenciais',
        'Invidious': f'{len(INVIDIOUS_URLS)} instância(s)' if YOUTUBE_AUDIO_ENABLED and INVIDIOUS_URLS else 'desativado',
        'Piped': f'{len(PIPED_URLS)} instância(s)' if YOUTUBE_AUDIO_ENABLED and PIPED_URLS else 'desativado',
        'SoundCloud': 'ativo',
        'Audius': 'chave configurada' if AUDIUS_API_KEY else 'acesso público',
        'Jamendo': 'configurado' if JAMENDO_CLIENT_ID else 'não configurado',
        'Lavalink / LavaSrc': ('configurado; modo anônimo' if LAVALINK_ENABLED and LAVALINK_HOST and LAVALINK_PASSWORD and wavelink else 'desativado ou incompleto'),
        'Openverse': 'catálogo aberto; licença na fonte' if OPENVERSE_ENABLED else 'desativado',
        'Internet Archive': 'áudio com licença explícita' if ARCHIVE_AUDIO_ENABLED else 'desativado',
        'Spotify': 'credenciais configuradas; metadados, não streaming' if SPOTIFY_CLIENT_ID and SPOTIFY_CLIENT_SECRET else 'sem credenciais',
    }
    lines = [f"**{name}**: {config} | {SOURCE_STATUS.get(name, 'ainda não consultado')[:160]}"
             for name, config in configured.items()]
    lines.append('\nEstado da configuração e última tentativa; não é garantia de disponibilidade.')
    chunks = ['']
    for line in lines:
        if len(chunks[-1]) + len(line) + 1 > 1900:
            chunks.append('')
        chunks[-1] += ('\n' if chunks[-1] else '') + line
    await interaction.response.send_message(chunks[0], ephemeral=True)
    for chunk in chunks[1:]:
        await interaction.followup.send(chunk, ephemeral=True)


@bot.tree.command(name="youtube", description="Abre um vídeo do YouTube ou uma pesquisa no player oficial.")
@app_commands.describe(busca="Link do vídeo ou artista e música")
async def youtube_link_command(interaction: discord.Interaction, busca: str):
    busca = normalize_music_query(busca)
    vid = youtube_video_id(busca)
    url = ('https://www.youtube.com/watch?v=' + vid if vid else
           'https://www.youtube.com/results?search_query=' + quote(busca, safe=''))
    view = discord.ui.View()
    view.add_item(discord.ui.Button(label="Abrir no YouTube", url=url))
    await interaction.response.send_message("Abra o player oficial ou compartilhe o link na atividade Watch Together. O Neko não retransmite este vídeo.", view=view, ephemeral=True)


@bot.tree.command(name="gravacao", description="Identifica artista, gravação e ISRC, quando disponíveis.")
@app_commands.describe(busca="Artista - Música ou link do Spotify")
async def recording_command(interaction: discord.Interaction, busca: str):
    await interaction.response.defer(thinking=True, ephemeral=True)
    track_id = spotify_track_id(busca)
    if track_id:
        try:
            ref = await spotify_expectation(track_id)
            label = discord.utils.escape_markdown(f'{ref.artist_display} - {ref.title}')
            bandcamp = 'https://bandcamp.com/search?q=' + quote(ref.artist_display + ' ' + ref.title, safe='')
            await interaction.followup.send(f'**{label}**\nISRC: {", ".join(sorted(ref.isrcs)) or "não informado"}\nDuração: {format_time(ref.duration_ms // 1000)}\nFonte dos metadados: Spotify (ID confirmado)\nhttps://open.spotify.com/track/{track_id}\nBandcamp (pesquisa): {bandcamp}', ephemeral=True, allowed_mentions=discord.AllowedMentions.none())
        except Exception as error:
            await interaction.followup.send(str(error)[:300], ephemeral=True)
        return
    expected = explicit_expectation(busca)
    if not expected:
        await interaction.followup.send("Use Artista - Música para identificar a gravação com mais precisão.", ephemeral=True)
        return
    try:
        await asyncio.wait_for(enrich_itunes(expected), timeout=14)
    except asyncio.TimeoutError:
        source_status('Apple / iTunes', 'tempo limite de enriquecimento')
    rows = await musicbrainz_recordings(busca, expected)
    merge_recordings(expected, rows)
    lines = []
    for row in rows[:4]:
        label = discord.utils.escape_markdown(f"{', '.join(row['artists'])} - {row['title']}")[:150]
        codes = ', '.join(row['isrcs']) or 'não informado'
        lines.append(f"**{label}** | ISRC: {codes[:150]}")
        if re.fullmatch(r'[a-f0-9-]{36}', str(row.get('mbid') or '')):
            lines.append('https://musicbrainz.org/recording/' + row['mbid'])
    if rows or expected.catalog_links:
        lines.append('Títulos pesquisados: ' + ', '.join(discord.utils.escape_markdown(v) for v in expected.aliases[:5]))
    if expected.catalog_links:
        lines.append('Links de catálogo (não garantem reprodução):')
        lines.extend(expected.catalog_links[:4])
    links = await audiomack_catalog(busca, expected)
    if links:
        lines.append('Audiomack (links do catálogo, não áudio para o bot):')
        lines.extend(links)
    if not lines:
        lines.append('Não encontrei metadados correspondentes. Nenhuma gravação foi confirmada.')
    lines.append('Bandcamp (pesquisa): https://bandcamp.com/search?q=' + quote(expected.artist + ' ' + expected.title, safe=''))
    await interaction.followup.send(('\n'.join(lines))[:1900], ephemeral=True, allowed_mentions=discord.AllowedMentions.none())


@bot.tree.command(name="audio_modo", description="Seleciona o modo de áudio para as próximas faixas.")
@app_commands.guild_only()
@app_commands.choices(modo=[app_commands.Choice(name="Opus direto (FFmpeg)", value="opus"),
                            app_commands.Choice(name="PCM (discord.py)", value="pcm")])
async def audio_mode_command(interaction: discord.Interaction, modo: str):
    player = get_player(interaction.guild_id)
    player.audio_mode = modo
    log.info("Modo de áudio alterado: %s", modo)
    await interaction.response.send_message(
        f"Modo **{modo.upper()}** selecionado para as próximas faixas.", ephemeral=True)


@bot.tree.command(name="teste_audio", description="Toca um sinal de 5 segundos para diagnosticar a voz.")
@app_commands.guild_only()
@app_commands.choices(modo=[app_commands.Choice(name="Opus direto (FFmpeg)", value="opus"),
                            app_commands.Choice(name="PCM (discord.py)", value="pcm")])
async def test_audio_command(interaction: discord.Interaction, modo: str = "opus"):
    await interaction.response.defer(thinking=True, ephemeral=True)
    if not interaction.user.voice or not interaction.user.voice.channel:
        await interaction.followup.send("Entre em um canal de voz primeiro.", ephemeral=True)
        return
    player = get_player(interaction.guild_id)
    loop = asyncio.get_running_loop()
    finished = loop.create_future()
    async with player.lock:
        if (player.current or player.queue or player.blocks or
                (player.voice and (player.voice.is_playing() or player.voice.is_paused()))):
            await interaction.followup.send("Pare a reprodução antes do teste (/parar limpa a fila e o rodízio).", ephemeral=True)
            return
        source = None
        try:
            player = await connect_voice(interaction)
            if not player:
                return
            voice = player.voice
            start_sent, start_failed = voice_snapshot(voice)
            source = create_audio_source("sine=frequency=440:sample_rate=48000", modo,
                                         0.65, "teste 440Hz", tone=True)
            log.info("Teste áudio: modo=%s conectado=%s opus_carregado=%s latência=%s",
                     modo, player.voice.is_connected(), discord.opus.is_loaded(), player.voice.latency)

            def complete(error):
                if not finished.done():
                    finished.set_result(error)

            def after_test(error):
                loop.call_soon_threadsafe(complete, error)

            player.voice.play(source, after=after_test)
        except Exception as error:
            if source:
                source.cleanup()
            log.exception("Falha ao iniciar teste de áudio")
            await interaction.followup.send(f"Falha no teste: {type(error).__name__}. Confira os logs.", ephemeral=True)
            return
    await interaction.followup.send(f"Teste **{modo.upper()}**: escute o sinal de 440 Hz por 5 segundos.", ephemeral=True)
    try:
        error = await asyncio.wait_for(finished, timeout=15)
    except asyncio.TimeoutError:
        if player.voice and player.voice.source is source:
            player.voice.stop()
        log.warning("Teste áudio [%s]: tempo limite, frames=%d", modo, source.frames)
        await interaction.followup.send("Tempo limite do teste. Confira os logs.", ephemeral=True)
        return
    sent, failed = voice_snapshot(voice)
    log_voice_state(voice, "fim do teste")
    log.info("Resultado teste áudio [%s]: frames=%d bytes=%d UDP_enviados=%d UDP_falhas=%d erro=%s",
             modo, source.frames, source.bytes_read, sent-start_sent, failed-start_failed, repr(error))
    await interaction.followup.send(
        f"Teste **{modo.upper()}** concluído: {source.frames} frames lidos; "
        f"UDP enviados ao socket: {sent-start_sent}; falhas: {failed-start_failed}; "
        f"erro: {type(error).__name__ if error else ('sem frames' if not source.frames else 'nenhum reportado')}. "
        "O envio local não confirma recebimento pelo Discord. Você ouviu o sinal?",
        ephemeral=True)
    # Se chegaram faixas durante o teste, retoma a fila normalmente.
    await play_next(player)


@bot.tree.command(
    name="play",
    description="Toca uma música pelo nome ou link.",
)
@app_commands.describe(busca="Nome da música ou link")
async def play(interaction: discord.Interaction, busca: str):
    await interaction.response.defer(thinking=True)

    busca = normalize_music_query(busca)
    if LAVALINK_ENABLED and LAVALINK_AUTO and youtube_video_id(busca) and not is_playlist_url(busca):
        try:
            await start_lavalink(interaction, busca)
        except Exception as error:
            await interaction.followup.send("Lavalink: " + lavalink_safe_error(error))
        return
    player = await connect_voice(interaction)
    if not player:
        return

    # Link de playlist inteira: carrega todas as faixas.
    if is_playlist_url(busca):
        await add_playlist_link(interaction, player, busca)
        return

    try:
        track = await resolve_track(busca, interaction.user)
    except Exception as error:
        if LAVALINK_ENABLED and LAVALINK_AUTO and (spotify_track_id(busca) or deezer_track_id(busca)):
            try:
                await start_lavalink(interaction, busca)
                return
            except Exception as node_error:
                await interaction.followup.send(f"Fonte normal: {str(error)[:220]}\nLavalink: {lavalink_safe_error(node_error)}")
                return
        await interaction.followup.send(
            f"Não consegui encontrar a música: {str(error)[:300]}"
        )
        return

    if is_lavalink_voice(interaction.guild.voice_client):
        await interaction.followup.send("Lavalink ativo. Use /parar antes de voltar à fila normal.", ephemeral=True)
        return
    original_vid = youtube_video_id(busca)
    source_note = f" • Fonte: {track.source_name}" if track.source_name else ""
    if original_vid and track.source_name not in ('YouTube', 'YouTube Music', 'Invidious', 'Piped'):
        source_note += " (versão alternativa; pode não ser o áudio do vídeo original)"
    if player.current or (
        player.voice and (
            player.voice.is_playing()
            or player.voice.is_paused()
        )
    ):
        if len(player.queue) >= MAX_QUEUE:
            await interaction.followup.send(
                "A fila atingiu o limite."
            )
            return

        player.queue.append(track)
        await interaction.followup.send(
            f"➕ Adicionada à fila: **{track.title}**{source_note}"
        )
        await update_panel(player)
    else:
        player.queue.append(track)
        await interaction.followup.send(
            f"🎵 Preparando: **{track.title}**{source_note}"
        )
        await play_next(player)


@bot.tree.command(
    name="playlist",
    description="Adiciona uma playlist inteira por link.",
)
@app_commands.describe(
    link="Link da playlist (YouTube, SoundCloud ou Spotify)"
)
async def playlist_link_command(
    interaction: discord.Interaction,
    link: str,
):
    await interaction.response.defer(thinking=True)

    if not link.startswith(("http://", "https://")):
        await interaction.followup.send(
            "Envie o link completo da playlist (começando com https://)."
        )
        return

    player = await connect_voice(interaction)
    if not player:
        return

    await add_playlist_link(interaction, player, link)


@bot.tree.command(
    name="playduspika",
    description="Adiciona uma playlist ao rodízio (uma toca depois da outra).",
)
@app_commands.describe(
    link="Link da playlist (YouTube, SoundCloud ou Spotify)"
)
async def rotation_add_command(
    interaction: discord.Interaction,
    link: str,
):
    await interaction.response.defer(thinking=True)

    link = link.strip()
    if not link.startswith(("http://", "https://")):
        await interaction.followup.send(
            "Envie o link completo da playlist (começando com https://)."
        )
        return

    if not looks_like_playlist(link):
        await interaction.followup.send(
            "Esse link não parece ser de uma playlist. "
            "Para uma música só, use `/play`."
        )
        return

    player = await connect_voice(interaction)
    if not player:
        return

    if len(player.blocks) >= MAX_BLOCKS:
        await interaction.followup.send(
            f"O rodízio já tem {MAX_BLOCKS} playlists. Remova alguma "
            "em `/playduspika_lista` para adicionar outra."
        )
        return

    try:
        tracks, title = await expand_playlist(link, interaction.user)
    except Exception as error:
        log.error(
            "Falha ao carregar playlist do rodízio %r: %s",
            link,
            clean_error(error),
        )
        reason = friendly_reason(error) or clean_error(error)[:250]
        await interaction.followup.send(
            f"Não consegui carregar a playlist: {reason}"
        )
        return

    block = add_block(player, link, title, interaction.user, tracks)
    position = len(player.blocks)

    message = (
        f"📋 **{block.title}** entrou no rodízio como playlist nº "
        f"{position} ({len(block.items)} faixas)."
    )
    if position > 1:
        message += " Ela toca quando a anterior terminar."

    await interaction.followup.send(message)
    await kick(player)


@bot.tree.command(
    name="playduspika_lista",
    description="Mostra as playlists do rodízio e permite remover/substituir.",
)
async def rotation_list_command(interaction: discord.Interaction):
    player = get_player(interaction.guild_id)

    await interaction.response.send_message(
        embed=blocks_embed(player),
        view=RotationView(player),
        ephemeral=True,
    )


@bot.tree.command(
    name="adicionar_varios",
    description="Adiciona vários links ou nomes de uma vez.",
)
async def add_many_command(interaction: discord.Interaction):
    await interaction.response.send_modal(MultiAddModal())


@bot.tree.command(
    name="limpar",
    description="Limpa a fila (a música atual e o rodízio continuam).",
)
async def clear_command(interaction: discord.Interaction):
    p = get_player(interaction.guild_id)
    removed = len(p.queue)
    p.queue.clear()

    await interaction.response.send_message(
        f"Fila limpa ({removed} faixas removidas)."
    )
    await update_panel(p)


@bot.tree.command(
    name="painel",
    description="Envia o painel de música.",
)
async def panel_command(interaction: discord.Interaction):
    player = get_player(interaction.guild_id)
    player.channel = interaction.channel

    await interaction.response.defer(ephemeral=True)
    await update_panel(player)
    await interaction.followup.send(
        "Painel atualizado.",
        ephemeral=True,
    )


@bot.tree.command(
    name="fila",
    description="Mostra a fila de músicas.",
)
async def queue_command(interaction: discord.Interaction):
    p = get_player(interaction.guild_id)

    if not p.queue:
        await interaction.response.send_message(
            "A fila está vazia.",
            ephemeral=True,
        )
        return

    text = "\n".join(
        f"{i}. {track.title[:80]}"
        for i, track in enumerate(list(p.queue)[:20], 1)
    )

    await interaction.response.send_message(
        text[:1900],
        ephemeral=True,
    )


@bot.tree.command(name="pular", description="Pula a música atual.")
async def skip_command(interaction: discord.Interaction):
    if interaction.guild and is_lavalink_voice(interaction.guild.voice_client):
        await interaction.response.defer(ephemeral=True)
        try:
            await close_lavalink_voice(interaction.guild.voice_client)
            await interaction.followup.send('Faixa Lavalink encerrada.')
        except Exception as error:
            await interaction.followup.send(lavalink_safe_error(error))
        return
    p = get_player(interaction.guild_id)

    if p.voice and (
        p.voice.is_playing() or p.voice.is_paused()
    ):
        p.voice.stop()
        await interaction.response.send_message("Faixa pulada.")
    else:
        await interaction.response.send_message(
            "Nenhuma música está tocando.",
            ephemeral=True,
        )


@bot.tree.command(
    name="parar",
    description="Para a música e limpa a fila e o rodízio.",
)
async def stop_command(interaction: discord.Interaction):
    if interaction.guild and is_lavalink_voice(interaction.guild.voice_client):
        await interaction.response.defer(ephemeral=True)
        try:
            await close_lavalink_voice(interaction.guild.voice_client)
            await interaction.followup.send('Reprodução Lavalink parada.')
        except Exception as error:
            await interaction.followup.send(lavalink_safe_error(error))
        return
    p = get_player(interaction.guild_id)
    p.queue.clear()
    clear_rotation(p)
    p.current = None
    p.loop = False

    if p.voice:
        p.voice.stop()

    await interaction.response.send_message(
        "Reprodução parada, fila e rodízio limpos."
    )
    await update_panel(p)


@bot.tree.command(
    name="sair",
    description="Desconecta do canal de voz.",
)
async def leave_command(interaction: discord.Interaction):
    if interaction.guild and is_lavalink_voice(interaction.guild.voice_client):
        await interaction.response.defer(ephemeral=True)
        try:
            await close_lavalink_voice(interaction.guild.voice_client)
            await interaction.followup.send('Neko saiu do canal de voz.')
        except Exception as error:
            await interaction.followup.send(lavalink_safe_error(error))
        return
    p = get_player(interaction.guild_id)

    if p.voice and p.voice.is_connected():
        await p.voice.disconnect()

    p.voice = None
    p.current = None
    p.queue.clear()
    clear_rotation(p)

    await interaction.response.send_message(
        "Neko saiu do canal de voz."
    )


@bot.tree.command(
    name="letra",
    description="Pesquisa a letra da música atual ou de outra faixa.",
)
@app_commands.describe(
    musica="Nome da música. Deixe vazio para a faixa atual."
)
async def lyrics_command(
    interaction: discord.Interaction,
    musica: str = None,
):
    await interaction.response.defer(thinking=True)

    if not musica:
        p = get_player(interaction.guild_id)
        if not p.current:
            await interaction.followup.send(
                "Não há música atual. Informe o nome da faixa."
            )
            return
        musica = p.current.title

    url = f"https://lrclib.net/api/search?q={quote(musica)}"

    try:
        async with aiohttp.ClientSession() as session:
            async with session.get(
                url,
                timeout=aiohttp.ClientTimeout(total=15),
            ) as response:
                if response.status != 200:
                    raise ValueError("Serviço de letras indisponível.")
                results = await response.json()

        item = next(
            (result for result in results
             if result.get("plainLyrics")),
            None,
        )

        if not item:
            await interaction.followup.send(
                "Não encontrei uma letra disponível para essa faixa."
            )
            return

        lyrics = item["plainLyrics"]
        heading = (
            f"**{item.get('trackName', musica)}**"
            f" • {item.get('artistName', 'Artista desconhecido')}\n"
        )

        # Discord limita cada mensagem a 2000 caracteres.
        await interaction.followup.send(
            heading + lyrics[:1900]
        )

    except Exception:
        await interaction.followup.send(
            "Não consegui consultar as letras neste momento."
        )


# ---------------------------------------------------------------
# Músicas locais: /musica, /musica_todas, /musica_lista ...
# ---------------------------------------------------------------

async def local_file_autocomplete(
    interaction: discord.Interaction,
    current: str,
):
    return [
        app_commands.Choice(name=name, value=name)
        for name in list_local_files()
        if current.lower() in name.lower()
    ][:25]


@bot.tree.command(
    name="musica",
    description="Toca um arquivo de música da pasta do bot.",
)
@app_commands.describe(nome="Nome do arquivo (comece a digitar)")
async def local_play_command(
    interaction: discord.Interaction,
    nome: str,
):
    await interaction.response.defer(thinking=True)

    try:
        track = local_track(nome, interaction.user)
    except ValueError as error:
        await interaction.followup.send(
            f"{error} Veja os nomes com `/musica_lista`."
        )
        return

    player = await connect_voice(interaction)
    if not player:
        return

    added, _ = add_tracks(player, [track])
    if not added:
        await interaction.followup.send("A fila atingiu o limite.")
        return

    await interaction.followup.send(
        f"🎵 Adicionada à fila: **{track.title}**"
    )
    await kick(player)


@local_play_command.autocomplete("nome")
async def local_play_autocomplete(interaction, current):
    return await local_file_autocomplete(interaction, current)


@bot.tree.command(
    name="musica_todas",
    description="Coloca todos os arquivos da pasta de músicas na fila.",
)
@app_commands.describe(embaralhar="Embaralhar antes de adicionar")
async def local_all_command(
    interaction: discord.Interaction,
    embaralhar: bool = False,
):
    await interaction.response.defer(thinking=True)

    files = list_local_files()
    if not files:
        await interaction.followup.send(
            "A pasta de músicas está vazia. O dono pode enviar "
            "arquivos com `/musica_adicionar`."
        )
        return

    player = await connect_voice(interaction)
    if not player:
        return

    tracks = [
        Track(
            {
                "title": os.path.splitext(name)[0],
                "query": f"local:{name}",
                "uploader": "Arquivo local",
            },
            interaction.user,
        )
        for name in files
    ]
    if embaralhar:
        random.shuffle(tracks)

    added, skipped = add_tracks(player, tracks)

    message = f"📁 {added} músicas da pasta adicionadas à fila."
    if skipped:
        message += f" ({skipped} ficaram de fora: fila cheia.)"

    await interaction.followup.send(message)
    await kick(player)


@bot.tree.command(
    name="musica_lista",
    description="Lista os arquivos da pasta de músicas.",
)
async def local_list_command(interaction: discord.Interaction):
    files = list_local_files()

    if not files:
        await interaction.response.send_message(
            "A pasta de músicas está vazia. O dono pode enviar "
            "arquivos com `/musica_adicionar`.",
            ephemeral=True,
        )
        return

    lines = [f"{i}. {name}" for i, name in enumerate(files, 1)]
    text = f"**{len(files)} arquivos**\n" + "\n".join(lines)
    if len(text) > 1900:
        text = text[:1900].rsplit("\n", 1)[0] + "\n..."

    await interaction.response.send_message(text, ephemeral=True)


@bot.tree.command(
    name="musica_adicionar",
    description="Adiciona até 10 arquivos de áudio à pasta do Neko.",
)
@app_commands.describe(
    arquivo1="Primeiro arquivo de áudio",
    arquivo2="Segundo arquivo de áudio (opcional)",
    arquivo3="Terceiro arquivo de áudio (opcional)",
    arquivo4="Quarto arquivo de áudio (opcional)",
    arquivo5="Quinto arquivo de áudio (opcional)",
    arquivo6="Sexto arquivo de áudio (opcional)",
    arquivo7="Sétimo arquivo de áudio (opcional)",
    arquivo8="Oitavo arquivo de áudio (opcional)",
    arquivo9="Nono arquivo de áudio (opcional)",
    arquivo10="Décimo arquivo de áudio (opcional)",
)
async def local_add_command(
    interaction: discord.Interaction,
    arquivo1: discord.Attachment,
    arquivo2: discord.Attachment = None,
    arquivo3: discord.Attachment = None,
    arquivo4: discord.Attachment = None,
    arquivo5: discord.Attachment = None,
    arquivo6: discord.Attachment = None,
    arquivo7: discord.Attachment = None,
    arquivo8: discord.Attachment = None,
    arquivo9: discord.Attachment = None,
    arquivo10: discord.Attachment = None,
):
    """Permite que qualquer membro envie até 10 músicas por comando."""
    await interaction.response.defer(ephemeral=True, thinking=True)
    attachments = [item for item in (
        arquivo1, arquivo2, arquivo3, arquivo4, arquivo5,
        arquivo6, arquivo7, arquivo8, arquivo9, arquivo10,
    ) if item is not None]

    if not attachments:
        await interaction.followup.send(
            "Anexe pelo menos um arquivo de áudio.", ephemeral=True
        )
        return

    try:
        os.makedirs(MUSIC_DIR, exist_ok=True)
    except OSError as error:
        log.error("Não consegui criar a pasta de músicas: %s", error)
        await interaction.followup.send(
            "Não consegui acessar a pasta de músicas da hospedagem.",
            ephemeral=True,
        )
        return

    added, skipped = [], []
    for attachment in attachments:
        name = safe_filename(attachment.filename)
        if not name.lower().endswith(AUDIO_EXTS):
            skipped.append(f"{attachment.filename}: formato não aceito")
            continue
        if attachment.size > MAX_AUDIO_BYTES:
            skipped.append(f"{attachment.filename}: passa de 100 MB")
            continue

        path = os.path.join(MUSIC_DIR, name)
        if os.path.exists(path):
            # Evita sobrescrever arquivos já existentes; cria nome alternativo.
            stem, ext = os.path.splitext(name)
            counter = 2
            while os.path.exists(path):
                suffix = f" ({counter})"
                path = os.path.join(MUSIC_DIR, f"{stem[:80-len(suffix)]}{suffix}{ext}")
                counter += 1
            name = os.path.basename(path)

        try:
            await attachment.save(path)
            added.append(name)
        except Exception as error:
            log.error("Falha ao salvar %s: %s", name, error)
            skipped.append(f"{attachment.filename}: falha ao salvar")
            try:
                if os.path.exists(path) and os.path.getsize(path) == 0:
                    os.remove(path)
            except OSError:
                pass

    lines = []
    if added:
        lines.append(f"✅ **{len(added)} arquivo(s) adicionado(s):**")
        lines.extend(f"• {name}" for name in added[:15])
        if len(added) > 15:
            lines.append(f"• ... e mais {len(added) - 15} arquivo(s)")
    if skipped:
        lines.append(f"⚠️ **{len(skipped)} arquivo(s) não foram adicionados:**")
        lines.extend(f"• {reason}" for reason in skipped[:10])
    if added:
        lines.append("Use `/musica` para tocar uma faixa ou `/musica_lista` para ver os arquivos.")
        lines.append("Envie apenas músicas que você tem direito de usar.")
    await interaction.followup.send("\n".join(lines)[:1900], ephemeral=True)


def normalize_music_label(value):
    """Normaliza nomes para comparação, aceitando título com ou sem extensão."""
    value = os.path.basename(value.strip().strip("\"'`"))
    value = unicodedata.normalize("NFKC", value).casefold().strip()
    # Só remove uma extensão de áudio conhecida no final do texto.
    for ext in AUDIO_EXTS:
        if value.endswith(ext):
            value = value[:-len(ext)]
            break
    # Espaços repetidos e diferenças entre espaços não afetam a comparação.
    return re.sub(r"\s+", " ", value).strip()


@bot.tree.command(
    name="musica_remover",
    description="Remove arquivos por posição ou nome (só o dono).",
)
@app_commands.describe(
    nomes="Posições (1, 2) e/ou títulos com ou sem extensão, separados por vírgula"
)
async def local_remove_command(
    interaction: discord.Interaction,
    nomes: str,
):
    if not await owner_only(interaction):
        return

    # A numeração usa exatamente a mesma ordem alfabética de /musica_lista.
    files = list_local_files()
    if not files:
        await interaction.response.send_message(
            "A pasta de músicas está vazia.", ephemeral=True
        )
        return

    requested = [
        item.strip().strip("\"'`")
        for item in re.split(r"[,;\n]+", nomes)
        if item.strip()
    ]
    if not requested:
        await interaction.response.send_message(
            "Informe posições ou nomes. Exemplo: `1, 3, Gurenge`.",
            ephemeral=True,
        )
        return

    # Índices por nome completo e por título sem extensão.
    by_label = {}
    for filename in files:
        by_label.setdefault(normalize_music_label(filename), []).append(filename)

    targets, failed, seen = [], [], set()
    for item in requested:
        match = None
        if item.isdecimal():
            position = int(item)
            if 1 <= position <= len(files):
                match = files[position - 1]
            else:
                failed.append(f"posição {position} (a lista tem {len(files)} música(s))")
                continue
        else:
            key = normalize_music_label(item)
            matches = by_label.get(key, [])
            if len(matches) == 1:
                match = matches[0]
            elif len(matches) > 1:
                failed.append(f"{item[:80]} (há títulos repetidos; informe o nome completo com extensão)")
                continue

        if match is None:
            failed.append(item[:100])
            continue
        key = match.casefold()
        if key not in seen:
            seen.add(key)
            targets.append(match)

    removed = []
    for filename in targets:
        try:
            os.remove(safe_music_path(filename))
            removed.append(filename)
        except (ValueError, OSError):
            failed.append(filename[:100])

    lines = []
    if removed:
        lines.append(f"🗑 **{len(removed)} arquivo(s) removido(s):**")
        lines.extend(f"• {filename}" for filename in removed[:15])
        if len(removed) > 15:
            lines.append(f"• ... e mais {len(removed) - 15} arquivo(s)")
    if failed:
        lines.append(f"⚠️ **{len(failed)} item(ns) não encontrado(s) ou não removido(s):**")
        lines.extend(f"• {item}" for item in failed[:10])
    await interaction.response.send_message(
        "\n".join(lines)[:1900] or "Nenhum arquivo foi removido.",
        ephemeral=True,
    )


@bot.tree.command(
    name="musica_limpar",
    description="Apaga todos os arquivos de música baixados (só o dono).",
)
@app_commands.describe(confirmar="Marque como verdadeiro para confirmar a exclusão de todos os arquivos")
async def local_clear_command(
    interaction: discord.Interaction,
    confirmar: bool = False,
):
    if not await owner_only(interaction):
        return

    files = list_local_files()
    if not files:
        await interaction.response.send_message(
            "A pasta de músicas já está vazia.", ephemeral=True
        )
        return

    if not confirmar:
        await interaction.response.send_message(
            f"⚠️ Há **{len(files)} arquivo(s)** na pasta. Para apagar todos, execute `/musica_limpar` novamente com `confirmar: verdadeiro`.",
            ephemeral=True,
        )
        return

    removed, failed = [], []
    for filename in files:
        try:
            os.remove(safe_music_path(filename))
            removed.append(filename)
        except (ValueError, OSError):
            failed.append(filename)

    message = f"🧹 Foram apagados **{len(removed)} de {len(files)}** arquivo(s) de música."
    if failed:
        message += "\nNão consegui apagar: " + ", ".join(failed[:10])
    await interaction.response.send_message(message[:1900], ephemeral=True)

# ---------------------------------------------------------------
# Playlists criadas pelo bot: /lista ...
# ---------------------------------------------------------------

lista = app_commands.Group(
    name="lista",
    description="Playlists salvas do servidor.",
    guild_only=True,
)
bot.tree.add_command(lista)


async def playlist_name_autocomplete(
    interaction: discord.Interaction,
    current: str,
):
    rows = list_playlists(interaction.guild_id)
    return [
        app_commands.Choice(name=name, value=name)
        for name, _, _ in rows
        if current.lower() in name.lower()
    ][:25]


@lista.command(
    name="criar",
    description="Cria uma playlist ou adiciona faixas a uma existente.",
)
@app_commands.describe(nome="Nome da playlist")
async def lista_create(
    interaction: discord.Interaction,
    nome: str,
):
    nome = nome.strip()[:50]
    if not nome:
        await interaction.response.send_message(
            "Informe um nome para a playlist.",
            ephemeral=True,
        )
        return

    await interaction.response.send_modal(CreateListModal(nome))


@lista_create.autocomplete("nome")
async def lista_create_autocomplete(interaction, current):
    return await playlist_name_autocomplete(interaction, current)


@lista.command(
    name="salvar_fila",
    description="Salva a fila atual como playlist.",
)
@app_commands.describe(nome="Nome da playlist")
async def lista_save_queue(
    interaction: discord.Interaction,
    nome: str,
):
    p = get_player(interaction.guild_id)
    tracks = ([p.current] if p.current else []) + list(p.queue)

    if not tracks:
        await interaction.response.send_message(
            "Não há músicas para salvar.",
            ephemeral=True,
        )
        return

    nome = nome.strip()[:50]
    items = [(t.title, track_query(t)) for t in tracks]
    created, total, added = add_to_playlist(
        interaction.guild_id,
        nome,
        interaction.user.id,
        items,
    )

    await interaction.response.send_message(
        saved_message(nome, created, total, added),
        ephemeral=True,
    )


@lista_save_queue.autocomplete("nome")
async def lista_save_autocomplete(interaction, current):
    return await playlist_name_autocomplete(interaction, current)


@lista.command(
    name="tocar",
    description="Coloca uma playlist salva na fila.",
)
@app_commands.describe(
    nome="Nome da playlist",
    embaralhar="Embaralhar as faixas antes de adicionar",
)
async def lista_play(
    interaction: discord.Interaction,
    nome: str,
    embaralhar: bool = False,
):
    await interaction.response.defer(thinking=True)

    playlist = get_playlist(interaction.guild_id, nome)
    if not playlist:
        await interaction.followup.send(
            f"Não encontrei a playlist **{nome}**. "
            "Veja as existentes com `/lista ver`."
        )
        return

    items = get_items(playlist[0])
    if not items:
        await interaction.followup.send("Essa playlist está vazia.")
        return

    player = await connect_voice(interaction)
    if not player:
        return

    tracks = [
        Track({"title": title, "query": query}, interaction.user)
        for title, query in items
    ]
    if embaralhar:
        random.shuffle(tracks)

    added, skipped = add_tracks(player, tracks)

    message = f"📃 **{playlist[1]}**: {added} faixas adicionadas à fila."
    if skipped:
        message += f" ({skipped} ficaram de fora: fila cheia.)"

    await interaction.followup.send(message)
    await kick(player)


@lista_play.autocomplete("nome")
async def lista_play_autocomplete(interaction, current):
    return await playlist_name_autocomplete(interaction, current)


@lista.command(
    name="ver",
    description="Mostra as playlists salvas ou as faixas de uma.",
)
@app_commands.describe(
    nome="Nome da playlist (deixe vazio para listar todas)"
)
async def lista_view(
    interaction: discord.Interaction,
    nome: str = None,
):
    if not nome:
        rows = list_playlists(interaction.guild_id)
        if not rows:
            await interaction.response.send_message(
                "Nenhuma playlist salva. Crie com `/lista criar`.",
                ephemeral=True,
            )
            return

        text = "\n".join(
            f"• **{name}** ({count} faixas)"
            for name, count, _ in rows
        )
        await interaction.response.send_message(
            text[:1900],
            ephemeral=True,
        )
        return

    playlist = get_playlist(interaction.guild_id, nome)
    if not playlist:
        await interaction.response.send_message(
            f"Não encontrei a playlist **{nome}**.",
            ephemeral=True,
        )
        return

    items = get_items(playlist[0])
    if not items:
        await interaction.response.send_message(
            "Essa playlist está vazia.",
            ephemeral=True,
        )
        return

    text = f"**{playlist[1]}** ({len(items)} faixas)\n" + "\n".join(
        f"{i}. {(title or query)[:80]}"
        for i, (title, query) in enumerate(items[:25], 1)
    )
    if len(items) > 25:
        text += f"\n... e mais {len(items) - 25}."

    await interaction.response.send_message(
        text[:1900],
        ephemeral=True,
    )


@lista_view.autocomplete("nome")
async def lista_view_autocomplete(interaction, current):
    return await playlist_name_autocomplete(interaction, current)


@lista.command(
    name="remover_faixa",
    description="Remove uma faixa de uma playlist salva.",
)
@app_commands.describe(
    nome="Nome da playlist",
    numero="Número da faixa (veja em /lista ver)",
)
async def lista_remove_track(
    interaction: discord.Interaction,
    nome: str,
    numero: int,
):
    playlist = get_playlist(interaction.guild_id, nome)
    if not playlist:
        await interaction.response.send_message(
            f"Não encontrei a playlist **{nome}**.",
            ephemeral=True,
        )
        return

    if not can_manage(interaction, playlist[2]):
        await interaction.response.send_message(
            "Só quem criou a playlist (ou quem tem Gerenciar "
            "Servidor) pode remover faixas.",
            ephemeral=True,
        )
        return

    removed = remove_playlist_item(playlist[0], numero)
    if removed is None:
        await interaction.response.send_message(
            "Número de faixa inválido.",
            ephemeral=True,
        )
        return

    await interaction.response.send_message(
        f"🗑 Removida: **{(removed or 'faixa')[:80]}**",
        ephemeral=True,
    )


@lista_remove_track.autocomplete("nome")
async def lista_remove_track_autocomplete(interaction, current):
    return await playlist_name_autocomplete(interaction, current)


@lista.command(
    name="apagar",
    description="Apaga uma playlist salva inteira.",
)
@app_commands.describe(nome="Nome da playlist")
async def lista_delete(
    interaction: discord.Interaction,
    nome: str,
):
    playlist = get_playlist(interaction.guild_id, nome)
    if not playlist:
        await interaction.response.send_message(
            f"Não encontrei a playlist **{nome}**.",
            ephemeral=True,
        )
        return

    if not can_manage(interaction, playlist[2]):
        await interaction.response.send_message(
            "Só quem criou a playlist (ou quem tem Gerenciar "
            "Servidor) pode apagá-la.",
            ephemeral=True,
        )
        return

    delete_playlist(playlist[0])
    await interaction.response.send_message(
        f"🗑 Playlist **{playlist[1]}** apagada.",
        ephemeral=True,
    )


@lista_delete.autocomplete("nome")
async def lista_delete_autocomplete(interaction, current):
    return await playlist_name_autocomplete(interaction, current)


# ---------------------------------------------------------------
# Perfil do bot: avatar e banner (somente o dono do bot)
# ---------------------------------------------------------------

async def owner_only(interaction):
    """Libera o comando apenas para o dono do bot."""
    if await bot.is_owner(interaction.user):
        return True

    await interaction.response.send_message(
        "Apenas o dono do bot pode usar este comando.",
        ephemeral=True,
    )
    return False


async def get_image_bytes(arquivo, link):
    """Lê a imagem/GIF enviada como anexo ou baixada de um link."""
    if arquivo:
        kind = (arquivo.content_type or "").split(";")[0].lower()
        if kind not in IMAGE_TYPES:
            raise ValueError("Envie uma imagem PNG, JPG, GIF ou WEBP.")
        if arquivo.size > MAX_IMAGE_BYTES:
            raise ValueError("A imagem passa de 10 MB.")
        return await arquivo.read()

    if link:
        if not link.startswith(("http://", "https://")):
            raise ValueError(
                "O link precisa começar com http:// ou https://."
            )

        async with aiohttp.ClientSession() as session:
            async with session.get(
                link,
                timeout=aiohttp.ClientTimeout(total=15),
                headers={"User-Agent": "Mozilla/5.0"},
            ) as response:
                if response.status != 200:
                    raise ValueError(
                        "Não consegui baixar a imagem desse link."
                    )

                kind = (
                    response.headers.get("Content-Type", "")
                    .split(";")[0]
                    .lower()
                )
                if kind not in IMAGE_TYPES:
                    raise ValueError(
                        "O link não aponta direto para uma imagem "
                        "PNG, JPG, GIF ou WEBP."
                    )

                data = await response.content.read(MAX_IMAGE_BYTES + 1)
                if len(data) > MAX_IMAGE_BYTES:
                    raise ValueError("A imagem passa de 10 MB.")
                return data

    raise ValueError(
        "Envie uma imagem/GIF no campo `arquivo` ou informe um `link`."
    )


async def update_profile(interaction, field, value, success_message):
    """Atualiza avatar/banner e trata limites do Discord."""
    if bot.user is None:
        await interaction.followup.send(
            "O Neko ainda não está conectado ao Discord.",
            ephemeral=True,
        )
        return

    try:
        await bot.user.edit(**{field: value})

    except TypeError:
        await interaction.followup.send(
            "A versão do discord.py pode estar desatualizada. "
            "Atualize com: pip install -U discord.py e reinicie o Neko.",
            ephemeral=True,
        )

    except discord.HTTPException as error:
        resposta = error.text or str(error)
        log.error(
            "Falha ao alterar %s: status=%s, código=%s, resposta=%s",
            field,
            error.status,
            error.code,
            resposta,
        )

        if error.status == 429 or "too fast" in resposta.lower():
            mensagem = (
                f"O Discord limitou a alteração de {field}. "
                "Não tente novamente repetidamente. Aguarde o limite "
                "ser liberado e tente uma vez."
            )
        else:
            mensagem = (
                f"O Discord recusou a alteração de {field}: "
                f"{resposta[:250]}"
            )

        await interaction.followup.send(mensagem, ephemeral=True)

    else:
        await interaction.followup.send(
            success_message,
            ephemeral=True,
        )


@bot.tree.command(
    name="avatar_definir",
    description="Define a foto/GIF de avatar do bot (só o dono).",
)
@app_commands.describe(
    arquivo="Imagem ou GIF para o avatar",
    link="Ou link direto para a imagem/GIF",
)
async def avatar_set_command(
    interaction: discord.Interaction,
    arquivo: discord.Attachment = None,
    link: str = None,
):
    if not await owner_only(interaction):
        return

    await interaction.response.defer(ephemeral=True)

    try:
        data = await get_image_bytes(arquivo, link)
    except Exception as error:
        await interaction.followup.send(str(error)[:300], ephemeral=True)
        return

    await update_profile(
        interaction,
        "avatar",
        data,
        "✅ Avatar atualizado.",
    )


@bot.tree.command(
    name="avatar_remover",
    description="Remove o avatar do bot (só o dono).",
)
async def avatar_remove_command(interaction: discord.Interaction):
    if not await owner_only(interaction):
        return

    await interaction.response.defer(ephemeral=True)
    await update_profile(
        interaction,
        "avatar",
        None,
        "✅ Avatar removido.",
    )


@bot.tree.command(
    name="banner_definir",
    description="Define a foto/GIF do banner do perfil do bot (só o dono).",
)
@app_commands.describe(
    arquivo="Imagem ou GIF para o banner",
    link="Ou link direto para a imagem/GIF",
)
async def banner_set_command(
    interaction: discord.Interaction,
    arquivo: discord.Attachment = None,
    link: str = None,
):
    if not await owner_only(interaction):
        return

    await interaction.response.defer(ephemeral=True)

    try:
        data = await get_image_bytes(arquivo, link)
    except Exception as error:
        await interaction.followup.send(str(error)[:300], ephemeral=True)
        return

    await update_profile(
        interaction,
        "banner",
        data,
        "✅ Banner atualizado.",
    )


@bot.tree.command(
    name="banner_remover",
    description="Remove o banner do perfil do bot (só o dono).",
)
async def banner_remove_command(interaction: discord.Interaction):
    if not await owner_only(interaction):
        return

    await interaction.response.defer(ephemeral=True)
    await update_profile(
        interaction,
        "banner",
        None,
        "✅ Banner removido.",
    )


@bot.tree.command(
    name="ajuda",
    description="Mostra os comandos do Neko.",
)
async def help_command(interaction: discord.Interaction):
    embed = discord.Embed(
        title="🐱 Neko • Ajuda",
        description=(
            "**Música**\n"
            "`/play busca` • Uma música por nome ou link\n"
            "`/playlist link` • Playlist inteira por link\n"
            "`/adicionar_varios` • Vários links/nomes de uma vez\n"
            "`/painel` • Mostra o painel com botões\n"
            "`/fila` • Mostra a fila\n"
            "`/limpar` • Limpa a fila\n"
            "`/pular` • Avança a faixa\n"
            "`/parar` • Para e limpa fila e rodízio\n"
            "`/sair` • Desconecta do canal\n"
            "`/letra [musica]` • Pesquisa letras\n"
            "`/fontes` • Configuração e último resultado das fontes de música\n"
            "`/gravacao Artista - Música` • Identifica a gravação e ISRC\n"
            "`/youtube busca` • Abre o player oficial\n"
            "`/teste_audio [modo]` • Testa o áudio com um sinal de 5 segundos\n"
            "`/audio_modo modo` • Seleciona Opus ou PCM para próximas faixas\n"
            "\n**Arquivos de música**\n"
            "`/musica nome` • Toca um arquivo da pasta\n"
            "`/musica_todas` • Toca todos os arquivos (opção de embaralhar)\n"
            "`/musica_lista` • Lista os arquivos\n"
            "\n**Rodízio de playlists**\n"
            "`/playduspika link` • Entra na sequência de playlists\n"
            "`/playduspika_lista` • Vê, remove ou substitui playlists\n"
            "\n**Playlists salvas**\n"
            "`/lista criar nome` • Cria ou adiciona faixas\n"
            "`/lavalink` • Diagnóstico do nó privado\n"
            "`/play_lavalink busca` • Teste isolado de uma faixa\n"
            "`/lista salvar_fila nome` • Salva a fila atual\n"
            "`/lista tocar nome` • Toca uma playlist salva\n"
            "`/lista ver [nome]` • Lista playlists ou faixas\n"
            "`/lista remover_faixa nome numero` • Tira uma faixa\n"
            "`/lista apagar nome` • Apaga a playlist\n"
            "\n**Gerenciamento de arquivos**\n"
            "`/musica_adicionar` • Qualquer membro pode enviar até 10 arquivos por vez\n"
            "`/musica_remover nomes` • Remove por posição ou nome, com/sem extensão (só o dono)\n"
            "`/musica_limpar confirmar` • Apaga todos os arquivos de música (só o dono)\n"
            "\n**Somente o dono do bot**\n"
            "`/avatar_definir` • Define o avatar (foto/GIF)\n"
            "`/avatar_remover` • Remove o avatar\n"
            "`/banner_definir` • Define o banner (foto/GIF)\n"
            "`/banner_remover` • Remove o banner\n"
        ),
        color=discord.Color.from_rgb(119, 86, 255),
    )

    await interaction.response.send_message(
        embed=embed,
        ephemeral=True,
    )



# ---------------------------------------------------------------
# Lavalink 4.2+ / Wavelink 3.5.2: transporte opcional, uma faixa.
# Não mistura a fila nativa com a conexão Wavelink e não usa OAuth.
# ---------------------------------------------------------------

def deezer_track_id(query):
    try:
        u = urlsplit(normalize_music_query(query))
        if u.hostname not in ('deezer.com', 'www.deezer.com'):
            return None
        m = re.fullmatch(r'/(?:[a-z]{2}(?:-[a-zA-Z]{2})?/)?track/(\d{1,20})/?', u.path)
        return m.group(1) if m else None
    except ValueError:
        return None


async def deezer_expectation(track_id):
    # Public catalog metadata only; never use preview, ARL or decrypt media.
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=8)) as session:
        data = await source_json(session, 'https://api.deezer.com/track/' + track_id)
    artist = (data.get('artist') or {}).get('name')
    title = data.get('title')
    duration = int(data.get('duration') or 0)
    if str(data.get('id')) != track_id or not artist or not title or duration <= 0:
        raise SourceUnavailable('Deezer: metadados da faixa não confirmados.')
    expected = MusicExpectation(f'{artist} - {title}', artist, title)
    expected.spotify_exact = True  # same strict recording validator, not Spotify authentication
    expected.spotify_artists = {music_label(artist)}
    expected.artist_display = artist
    expected.duration_ms = duration * 1000
    expected.isrcs = recording_isrcs(data)
    return expected


def is_lavalink_voice(voice):
    return wavelink is not None and isinstance(voice, wavelink.Player)


def lavalink_safe_error(error):
    # Do not expose authorization headers, URL secrets or traceback in Discord.
    if isinstance(error, SourceUnavailable):
        return str(error)[:300]
    if isinstance(error, (TimeoutError, asyncio.TimeoutError)):
        return 'Tempo limite de conexão ou carregamento do nó.'
    return 'Falha do nó (' + type(error).__name__ + '). Consulte os logs do Lavalink.'


def lavalink_uri():
    if not LAVALINK_ENABLED or not wavelink:
        raise SourceUnavailable('Modo desativado ou Wavelink não instalado.')
    if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9.-]{0,252}', LAVALINK_HOST) or not LAVALINK_PORT.isdigit() or not 1 <= int(LAVALINK_PORT) <= 65535 or not LAVALINK_PASSWORD:
        raise SourceUnavailable('Configure LAVALINK_HOST, LAVALINK_PORT e LAVALINK_PASSWORD.')
    return ('https' if LAVALINK_TLS else 'http') + '://' + LAVALINK_HOST + ':' + LAVALINK_PORT


async def lavalink_info():
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=8)) as session:
        async with session.get(lavalink_uri() + '/v4/info', headers={'Authorization': LAVALINK_PASSWORD}, allow_redirects=False) as response:
            if response.status != 200:
                raise SourceUnavailable(f'Nó respondeu HTTP {response.status}. Confira host, porta e senha.')
            info = await response.json()
    version = info.get('version') or {}
    if (int(version.get('major', 0)), int(version.get('minor', 0))) < (4, 2):
        raise SourceUnavailable('Atualize Lavalink para 4.2 ou superior (DAVE).')
    return info


async def get_lavalink_node():
    async with _lavalink_connect_lock:
        uri = lavalink_uri()
        try:
            node = wavelink.Pool.get_node(LAVALINK_NODE_ID)
        except Exception:
            node = None
        if node is not None and node.status == wavelink.NodeStatus.CONNECTED:
            return node
        if node is None or node.status == wavelink.NodeStatus.DISCONNECTED:
            await lavalink_info()
            if node is not None:
                await asyncio.wait_for(wavelink.Pool.close(), timeout=10)
            node = wavelink.Node(identifier=LAVALINK_NODE_ID, uri=uri, password=LAVALINK_PASSWORD, retries=1)
            await asyncio.wait_for(wavelink.Pool.connect(nodes=[node], client=bot), timeout=12)
        for _ in range(40):
            if node.status == wavelink.NodeStatus.CONNECTED:
                return node
            await asyncio.sleep(.2)
        raise SourceUnavailable('Nó não conectado por WebSocket. Confira os logs do Lavalink.')


def lavalink_candidate_info(track):
    # Only real YouTube tracks, not LavaSrc's virtual Spotify entry.
    # The original channel label is not cryptographic proof of ownership.
    author = str(track.author or '')
    return {'title': track.title, 'uploader': author, 'duration': track.length / 1000,
            'webpage_url': track.uri or '', 'isrc': getattr(track, 'isrc', None)}


def lavalink_matches(expected, track):
    if getattr(track, 'source', '') != 'youtube' or getattr(track, 'is_stream', False):
        return False
    info = lavalink_candidate_info(track)
    # In the absence of ISRC, require a Topic channel or an exact known catalog URL.
    # A name in a channel is not sufficient; label as metadata-only even on success.
    author = str(track.author or '')
    if re.search(r'\s+-\s+Topic$', author, re.I):
        info['artist'] = author
    return playback_match(expected, info)


async def lavalink_find(query, node):
    query = normalize_music_query(query)
    vid = youtube_video_id(query)
    if vid:
        rows = await asyncio.wait_for(wavelink.Pool.fetch_tracks('https://www.youtube.com/watch?v=' + vid, node=node), timeout=12)
        if not isinstance(rows, list):
            raise SourceUnavailable('Somente vídeos individuais são aceitos neste modo.')
        for row in rows:
            if row.source == 'youtube' and row.identifier == vid:
                return row, 'vídeo exato solicitado'
        raise SourceUnavailable('O nó não retornou o vídeo solicitado. Nenhuma substituição tocada.')
    sid, did = spotify_track_id(query), deezer_track_id(query)
    if sid:
        expected = await spotify_expectation(sid)
    elif did:
        expected = await deezer_expectation(did)
    else:
        raise SourceUnavailable('Use um link completo de faixa do Spotify/Deezer ou vídeo do YouTube.')
    queries = ['ytsearch:' + expected.artist + ' ' + expected.title]
    if expected.isrcs:
        queries.append('ytsearch:' + sorted(expected.isrcs)[0])
    async def search(q):
        return await asyncio.wait_for(wavelink.Pool.fetch_tracks(q, node=node), timeout=10)
    batches = await asyncio.gather(*(search(q) for q in queries), return_exceptions=True)
    if all(isinstance(batch, BaseException) for batch in batches):
        raise SourceUnavailable('Todas as buscas do nó falharam. Confira se o plugin YouTube foi carregado e se a fonte está disponível.')
    for batch in batches:
        if not isinstance(batch, list):
            continue
        for row in batch[:20]:
            if lavalink_matches(expected, row):
                return row, 'artista, título e duração compatíveis; áudio não autenticado por fingerprint'
    raise SourceUnavailable('Nenhum resultado concreto do YouTube com metadados compatíveis. A faixa virtual do Spotify não é áudio.')


async def close_lavalink_voice(voice):
    if not is_lavalink_voice(voice):
        return
    entry = _lavalink_sessions.get(voice.guild.id)
    if entry and entry[0] is not voice:
        return
    _lavalink_sessions.pop(voice.guild.id, None)
    await voice.disconnect()


class LavalinkControls(discord.ui.View):
    def __init__(self):
        super().__init__(timeout=None)

    def active_voice(self, interaction):
        voice = interaction.guild.voice_client if interaction.guild else None
        user_voice = getattr(interaction.user, 'voice', None)
        return voice if is_lavalink_voice(voice) and user_voice and user_voice.channel == voice.channel else None

    @discord.ui.button(label='Pausar / continuar', style=discord.ButtonStyle.primary)
    async def pause_track(self, interaction, button):
        voice = self.active_voice(interaction)
        if not voice:
            await interaction.response.send_message('Entre no canal de voz do Neko.', ephemeral=True)
            return
        await interaction.response.defer(ephemeral=True)
        await voice.pause(not voice.paused)
        await interaction.followup.send('Pausado.' if voice.paused else 'Retomado.')

    @discord.ui.button(label='Parar', style=discord.ButtonStyle.danger)
    async def stop_track(self, interaction, button):
        voice = self.active_voice(interaction)
        if not voice:
            await interaction.response.send_message('Entre no canal de voz do Neko.', ephemeral=True)
            return
        await interaction.response.defer(ephemeral=True)
        await close_lavalink_voice(voice)
        await interaction.followup.send('Modo Lavalink encerrado.')


async def start_lavalink(interaction, query):
    if not interaction.guild or not getattr(interaction.user, 'voice', None):
        raise SourceUnavailable('Entre em um canal de voz primeiro.')
    native = get_player(interaction.guild_id)
    async with native.lock:
        existing = interaction.guild.voice_client
        if is_lavalink_voice(existing) or native.queue or native.blocks or native.current or (existing and (existing.is_playing() or existing.is_paused())):
            raise SourceUnavailable('O modo experimental exige fila vazia. Não interrompi a reprodução atual; use /parar se quiser mudar de modo.')
        node = await get_lavalink_node()
        track, match_note = await lavalink_find(query, node)
        if existing:
            await existing.disconnect()
        native.voice = None
        voice = None
        try:
            voice = await asyncio.wait_for(interaction.user.voice.channel.connect(cls=wavelink.Player, self_deaf=True), timeout=15)
            voice.autoplay = wavelink.AutoPlayMode.disabled
            _lavalink_sessions[interaction.guild_id] = (voice, interaction.channel)
            source_status('Lavalink / LavaSrc', 'faixa selecionada; aguardando evento TrackStart')
            await asyncio.wait_for(voice.play(track, volume=int(native.volume * 100)), timeout=10)
        except BaseException:
            if is_lavalink_voice(voice or interaction.guild.voice_client):
                try:
                    await close_lavalink_voice(voice or interaction.guild.voice_client)
                except Exception:
                    pass
            raise
    await interaction.followup.send(f'🎵 Lavalink: **{discord.utils.escape_markdown(track.title[:150])}** ({match_note}). Aguardando início do áudio.', view=LavalinkControls(), allowed_mentions=discord.AllowedMentions.none())


@bot.event
async def on_wavelink_track_start(payload):
    voice = payload.player
    if not voice or not voice.guild:
        return
    entry = _lavalink_sessions.get(voice.guild.id)
    if entry and entry[0] is voice:
        source_status('Lavalink / LavaSrc', 'TrackStart recebido; confirme áudio no Discord')
        await entry[1].send('▶️ Lavalink iniciou a faixa. Confirme se o áudio está audível.')


@bot.event
async def on_wavelink_track_exception(payload):
    voice = payload.player
    log.warning('Lavalink TrackException: %s', str(payload.exception)[:500])
    source_status('Lavalink / LavaSrc', 'falha de reprodução; confira logs do nó')
    if voice and voice.guild:
        entry = _lavalink_sessions.get(voice.guild.id)
        if entry and entry[0] is voice:
            try:
                await entry[1].send('Lavalink não conseguiu abrir o áudio. Não será usada autenticação Google nem outra versão automaticamente.')
            finally:
                if _lavalink_sessions.get(voice.guild.id) == entry:
                    await close_lavalink_voice(voice)


@bot.event
async def on_wavelink_track_end(payload):
    voice = payload.player
    if voice and voice.guild:
        entry = _lavalink_sessions.get(voice.guild.id)
        if entry and entry[0] is voice:
            await close_lavalink_voice(voice)


@bot.event
async def on_wavelink_track_stuck(payload):
    voice = payload.player
    if voice and voice.guild:
        entry = _lavalink_sessions.get(voice.guild.id)
        if entry and entry[0] is voice:
            source_status('Lavalink / LavaSrc', 'áudio travado')
            try:
                await entry[1].send('Lavalink não recebeu áudio a tempo.')
            finally:
                if _lavalink_sessions.get(voice.guild.id) == entry:
                    await close_lavalink_voice(voice)


@bot.tree.command(name='lavalink', description='Verifica versão, plugins e fontes do nó privado.')
@app_commands.guild_only()
async def lavalink_command(interaction: discord.Interaction, spotify: str = ''):
    await interaction.response.defer(ephemeral=True)
    try:
        info = await lavalink_info()
        node = await get_lavalink_node()
        plugins = ', '.join(str(p.get('name')) + ' ' + str(p.get('version')) for p in info.get('plugins', [])) or 'nenhum'
        sources = ', '.join(info.get('sourceManagers', [])) or 'nenhuma'
        report = f"Lavalink: {info['version'].get('semver')} | WebSocket: {node.status.name}\nPlugins: {plugins[:500]}\nFontes: {sources[:500]}\nNeko não fornece cookies, OAuth ou tokens Google ao nó. Conexão não confirma reprodução."
        if spotify:
            sid = spotify_track_id(spotify)
            if not sid:
                raise SourceUnavailable('Use um link completo de faixa do Spotify no campo opcional.')
            try:
                rows = await asyncio.wait_for(wavelink.Pool.fetch_tracks('https://open.spotify.com/track/' + sid, node=node), timeout=12)
                matched = [r for r in rows if r.source == 'spotify' and r.identifier == sid] if isinstance(rows, list) else []
                report += '\nLavaSrc Spotify: ' + ('ID confirmado (somente metadados)' if matched else 'ID não confirmado')
            except Exception:
                report += '\nLavaSrc Spotify: falha na consulta de metadados.'
        await interaction.followup.send(report)
    except Exception as error:
        await interaction.followup.send(lavalink_safe_error(error))


@bot.tree.command(name='play_lavalink', description='Testa uma faixa pelo nó privado, sem misturar filas.')
@app_commands.guild_only()
@app_commands.describe(busca='Link completo de faixa Spotify/Deezer ou vídeo do YouTube')
async def play_lavalink_command(interaction: discord.Interaction, busca: str):
    await interaction.response.defer(thinking=True)
    try:
        await start_lavalink(interaction, busca)
    except Exception as error:
        source_status('Lavalink / LavaSrc', lavalink_safe_error(error))
        await interaction.followup.send(lavalink_safe_error(error))


if not TOKEN:
    raise RuntimeError(
        "Configure a variável de ambiente DISCORD_TOKEN."
    )

bot.run(TOKEN)
