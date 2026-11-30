import os
import shutil
import subprocess
import sys
import time
import urllib.request
import zipfile
import libtorrent as lt


def format_size(num_bytes: float) -> str:
    val = max(0.0, float(num_bytes))
    gb = 1024.0 ** 3
    mb = 1024.0 ** 2
    if val >= gb:
        return f"{val / gb:.2f} GB"
    return f"{val / mb:.1f} MB"


def render_progress(stage: str, pct: float, size_info: str = "", extra: str = "") -> None:
    clamped = max(0.0, min(100.0, pct))
    bar_len = 30
    filled = int(round(bar_len * clamped / 100.0))
    bar = "#" * filled + "-" * (bar_len - filled)
    size_part = f" ({size_info})" if size_info else ""
    extra_part = f" | {extra}" if extra else ""
    print(f"\r[{bar}] {clamped:6.2f}%{size_part} | {stage}{extra_part}", end="", flush=True)


def force_remove_path(target_path: str) -> None:
    if os.path.islink(target_path) or os.path.isfile(target_path):
        os.chmod(target_path, 0o777)
        os.remove(target_path)
    elif os.path.isdir(target_path):
        def handle_remove_readonly(func, path, exc_info):
            os.chmod(path, 0o777)
            func(path)

        shutil.rmtree(target_path, onerror=handle_remove_readonly)


def download_url_with_progress(url: str, dest_path: str, label: str) -> None:
    start_time = time.time()
    last_print = 0.0
    final_downloaded = 0
    final_total = 0

    def reporthook(block_num: int, block_size: int, total_size: int) -> None:
        nonlocal last_print, final_downloaded, final_total
        now = time.time()
        downloaded = max(0, block_num * block_size)
        if total_size > 0:
            downloaded = min(downloaded, total_size)
        final_downloaded = downloaded
        final_total = total_size
        elapsed = max(0.001, now - start_time)
        speed_mbps = (downloaded / elapsed) / 1000.0 / 125.0
        extra = f"Speed: {speed_mbps:.2f} Mbps"
        if total_size > 0:
            pct = (downloaded / total_size) * 100.0
            size_info = f"{format_size(downloaded)}/{format_size(total_size)}"
        else:
            pct = 0.0
            size_info = f"{format_size(downloaded)}/?"
        if now - last_print >= 0.1:
            render_progress(label, pct, size_info, extra)
            last_print = now

    urllib.request.urlretrieve(url, dest_path, reporthook=reporthook)
    actual_size = os.path.getsize(dest_path) if os.path.isfile(dest_path) else final_downloaded
    total_display = final_total if final_total > 0 else actual_size
    done_size = f"{format_size(actual_size)}/{format_size(total_display)}" if total_display > 0 else ""
    render_progress(label, 100.0, done_size, "Complete")
    print()


def download_and_extract(zip_url: str, base_dir: str) -> str:
    zip_name = "VIctory-NVIDIA-main.zip"
    zip_path = os.path.join(base_dir, zip_name)
    if os.path.exists(zip_path):
        force_remove_path(zip_path)
    download_url_with_progress(zip_url, zip_path, f"File: {zip_name}")
    extracted_dir = os.path.join(base_dir, "VIctory-NVIDIA-main")
    if os.path.exists(extracted_dir):
        force_remove_path(extracted_dir)
    with zipfile.ZipFile(zip_path, "r") as zf:
        members = zf.infolist()
        total_files = max(1, len(members))
        total_bytes = sum(m.file_size for m in members if not m.is_dir())
        extracted_bytes = 0
        for idx, member in enumerate(members, start=1):
            member_path = os.path.abspath(os.path.join(base_dir, member.filename))
            if not member.is_dir() and os.path.exists(member_path):
                force_remove_path(member_path)
            zf.extract(member, base_dir)
            if not member.is_dir():
                extracted_bytes += member.file_size
            pct = (extracted_bytes / total_bytes) * 100.0 if total_bytes > 0 else (idx / total_files) * 100.0
            size_info = f"{format_size(extracted_bytes)}/{format_size(total_bytes)}" if total_bytes > 0 else ""
            render_progress(f"Extracting: {zip_name}", pct, size_info)
    done_size = f"{format_size(total_bytes)}/{format_size(total_bytes)}" if total_bytes > 0 else ""
    render_progress(f"Extracting: {zip_name}", 100.0, done_size, "Complete")
    print()
    force_remove_path(zip_path)
    if not os.path.isdir(extracted_dir):
        for entry in os.listdir(base_dir):
            candidate = os.path.join(base_dir, entry)
            if os.path.isdir(candidate) and "victory" in entry.lower():
                extracted_dir = candidate
                break
    return extracted_dir


def ensure_gta6_dir(base_dir: str) -> str:
    gta6_dir = os.path.abspath(os.path.join(base_dir, "GTA6"))
    os.makedirs(gta6_dir, exist_ok=True)
    return gta6_dir


def download_file_to_dir(url: str, dest_dir: str, filename: str) -> str:
    dest_path = os.path.join(dest_dir, filename)
    if os.path.exists(dest_path):
        force_remove_path(dest_path)
    download_url_with_progress(url, dest_path, f"File: {filename}")
    return dest_path


def download_torrent(magnet_link: str, gta6_dir: str) -> str:
    ses = lt.session()
    ses.listen_on(6881, 6891)
    params = lt.parse_magnet_uri(magnet_link)
    params.save_path = gta6_dir
    flags_obj = getattr(lt, "torrent_flags", lt)
    if hasattr(flags_obj, "overwrite_existing_files"):
        params.flags = getattr(params, "flags", 0) | flags_obj.overwrite_existing_files
    handle = ses.add_torrent(params)
    while not handle.has_metadata():
        render_progress("Torrent: fetching metadata", 0.0, "", "Waiting for peers")
        time.sleep(0.5)
    torrent_name = handle.status().name or "Torrent"
    while not handle.is_seed():
        status = handle.status()
        current_name = status.name or torrent_name
        progress_pct = status.progress * 100.0
        down_mbps = status.download_rate / 1000.0 / 125.0
        total_wanted = status.total_wanted
        done_bytes = status.total_wanted_done
        size_info = f"{format_size(done_bytes)}/{format_size(total_wanted)}" if total_wanted > 0 else ""
        render_progress(
            f"Torrent: {current_name}",
            progress_pct,
            size_info,
            f"Speed: {down_mbps:.2f} Mbps | Peers: {status.num_peers}",
        )
        time.sleep(0.5)
    final_status = handle.status()
    final_total = final_status.total_wanted
    done_size = f"{format_size(final_total)}/{format_size(final_total)}" if final_total > 0 else ""
    render_progress(f"Torrent: {torrent_name}", 100.0, done_size, "Complete")
    print()
    return gta6_dir


def main() -> str:
    base_dir = os.path.abspath(os.getcwd())
    zip_url = "https://codeload.github.com/trustno1-coder/VIctory-NVIDIA/zip/refs/heads/main"
    exe_url = "https://archive.org/download/game_scarlett_master/game_scarlett_master.exe"
    magnet_link = "magnet:?xt=urn:btih:465d6a0eac381e68ca77115f44f19f0c968b9590&tr=udp://open.tracker.cl:1337/announce"

    extracted_dir = download_and_extract(zip_url, base_dir)
    gta6_full_path = ensure_gta6_dir(base_dir)
    download_file_to_dir(exe_url, gta6_full_path, "game_scarlett_master.exe")
    download_torrent(magnet_link, gta6_full_path)

    subprocess.run(
        ["powershell.exe", "-NoExit", "-Command", f'cd "{base_dir}"'],
        check=False,
    )

    subprocess.run(
        ["setx", "VICTORY_GAME_DIR", gta6_full_path],
        check=True,
    )

    cmd_path = os.path.join(extracted_dir, "Get-NVIDIA-DLSS.cmd")
    if os.path.isfile(cmd_path):
        subprocess.run(
            ["cmd.exe", "/c", cmd_path],
            cwd=extracted_dir,
            check=False,
        )

    print("done")
    return base_dir


if __name__ == "__main__":
    result_folder = main()
    sys.stdout.write(result_folder + "\n")
