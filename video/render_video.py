#!/usr/bin/env python3
"""Render 20 animated Guóhuà beats via headless Chromium and crossfade-stitch into MP4 (v5)."""

import os
import subprocess
import sys

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STAGE_HTML = os.path.join(REPO_ROOT, "video", "stage.html")
BUILD_DIR = "/tmp/vid_build_v5"
FRAMES_DIR = os.path.join(BUILD_DIR, "frames")
AUDIO_DIR = os.path.join(BUILD_DIR, "audio")
OUT_MP4 = os.path.join(REPO_ROOT, "docs", "clinical-privacy-proof.mp4")

NUM_BEATS = 20
FPS = 30
XFADE = 0.30
SCENE_BREAKS = {0, 3, 6, 8, 12, 15, 17}  # gentle breath after finishing a scene


def run(cmd: list[str]) -> None:
    res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if res.returncode != 0:
        print("COMMAND FAILED:", " ".join(cmd), file=sys.stderr)
        print(res.stderr, file=sys.stderr)
        sys.exit(res.returncode)


def audio_duration(path: str) -> float:
    res = subprocess.run(
        [
            "ffprobe",
            "-v",
            "error",
            "-show_entries",
            "format=duration",
            "-of",
            "default=noprint_wrappers=1:nokey=1",
            path,
        ],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=True,
    )
    return float(res.stdout.strip())


def render_beats() -> None:
    os.makedirs(FRAMES_DIR, exist_ok=True)
    for i in range(NUM_BEATS):
        out_png = os.path.join(FRAMES_DIR, f"beat_{i:02d}.png")
        url = f"file://{STAGE_HTML}?beat={i}"
        run(
            [
                "chromium",
                "--headless=new",
                "--no-sandbox",
                "--disable-gpu",
                "--hide-scrollbars",
                "--user-data-dir=/tmp/chrome-prof",
                "--window-size=1920,1080",
                f"--screenshot={out_png}",
                url,
            ]
        )
        print(f"Rendered {out_png}")


def assemble_video() -> None:
    steps: list[float] = []
    padded_audios: list[str] = []
    padded_dir = os.path.join(BUILD_DIR, "padded_audio")
    os.makedirs(padded_dir, exist_ok=True)

    for i in range(NUM_BEATS):
        src_wav = os.path.join(AUDIO_DIR, f"beat_{i:02d}.wav")
        dur = audio_duration(src_wav)
        lead = 0.25 if i == 0 else 0.16
        tail = 1.15 if i == NUM_BEATS - 1 else (0.45 if i in SCENE_BREAKS else 0.18)
        step_len = lead + dur + tail
        steps.append(step_len)

        wav = os.path.join(padded_dir, f"a_{i:02d}.wav")
        run(
            [
                "ffmpeg",
                "-y",
                "-i",
                src_wav,
                "-af",
                f"adelay={int(lead * 1000)}|{int(lead * 1000)},apad=whole_dur={step_len:.3f}",
                "-ar",
                "48000",
                "-ac",
                "2",
                "-t",
                f"{step_len:.3f}",
                wav,
            ]
        )
        padded_audios.append(wav)

    audio_list = os.path.join(BUILD_DIR, "audio_concat.txt")
    with open(audio_list, "w", encoding="utf-8") as f:
        for w in padded_audios:
            f.write(f"file '{w}'\n")
    full_audio = os.path.join(BUILD_DIR, "full_audio.wav")
    run(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", audio_list, "-c", "copy", full_audio])

    cmd = ["ffmpeg", "-y"]
    for i in range(NUM_BEATS):
        png = os.path.join(FRAMES_DIR, f"beat_{i:02d}.png")
        clip_len = steps[i] + (XFADE if i < NUM_BEATS - 1 else 0.0)
        cmd += ["-loop", "1", "-framerate", str(FPS), "-t", f"{clip_len:.3f}", "-i", png]
    cmd += ["-i", full_audio]

    fc_parts: list[str] = []
    for i in range(NUM_BEATS):
        fc_parts.append(f"[{i}:v]scale=1920:1080,format=yuv420p,setsar=1[v{i}]")

    prev_label = "v0"
    offset = 0.0
    for i in range(NUM_BEATS - 1):
        offset += steps[i]
        out_label = f"xf{i}"
        fc_parts.append(
            f"[{prev_label}][v{i+1}]xfade=transition=fade:duration={XFADE:.3f}:offset={offset:.3f}[{out_label}]"
        )
        prev_label = out_label

    total_dur = sum(steps)
    fc_parts.append(
        f"[{prev_label}]fade=t=in:st=0:d=0.35,fade=t=out:st={total_dur - 0.50:.3f}:d=0.50[vout]"
    )

    cmd += [
        "-filter_complex",
        ";".join(fc_parts),
        "-map",
        "[vout]",
        "-map",
        f"{NUM_BEATS}:a",
        "-c:v",
        "libx264",
        "-preset",
        "medium",
        "-crf",
        "18",
        "-pix_fmt",
        "yuv420p",
        "-c:a",
        "aac",
        "-b:a",
        "192k",
        "-movflags",
        "+faststart",
        "-shortest",
        OUT_MP4,
    ]

    run(cmd)
    print(f"Successfully assembled {OUT_MP4} (total {total_dur:.1f}s across {NUM_BEATS} animated beats)")


if __name__ == "__main__":
    render_beats()
    assemble_video()
