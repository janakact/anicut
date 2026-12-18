#!/usr/bin/env python3
"""Synthesize natural, human-sounding narration via local Kokoro-82M ONNX (20 beats, v5)."""

import os
import soundfile as sf
from kokoro_onnx import Kokoro

MODEL_PATH = "/tmp/kokoro-models/kokoro-v1.0.int8.onnx"
VOICES_PATH = "/tmp/kokoro-models/voices-v1.0.bin"
OUT_DIR = "/tmp/vid_build_v5/audio"

# af_heart is Kokoro-82M's highest-rated (Grade A) natural, expressive English voice.
VOICE = "af_heart"
SPEED = 1.06

BEATS = [
    # Scene 1: AI Complexity Hook (1 beat — voice says "ten times", slide does not)
    "In the world of AI, agents write code ten times faster than humans can review it. That means software complexity, and subtle edge-case bugs, grow just as fast. So how do you actually trust what an agent ships?",

    # Scene 2: Three Ways to Safety (3 animated beats)
    "There are three ways to keep software safe. First: unit tests. They're easy, sure—but they only check the handful of cases you remembered to write. Untested edge cases still leak.",
    "Second: built-in compiler laws, like Bend 2, where the compiler enforces rules directly. Better, because it catches mistakes at compile time—but you're limited to discrete rules the compiler supports, and tied to a separate runtime.",
    "Because of the limitations of those first two, we follow a third option. You freeze the theorems you care about in Lean 4, and the AI agent writes both the code and the proof—using all of modern mathematics, not capped by a compiler—then compiles straight into Rust.",

    # Scene 3: Spec-Locked Agent Workflow (3 animated beats)
    "Here's how it works in practice. First, you lock your invariants in Spec dot lean—a human-owned contract the agent can't touch.",
    "Second, the AI agent builds the integration pipeline and writes the full Lean 4 proof for every single theorem in your spec.",
    "And third, once Lean's kernel signs off with zero sorries, that exact verified core compiles through C FFI into a fast Rust binary for production.",

    # Scene 4: Objective & Frozen Theorems FIRST — before building the pipeline! (2 beats)
    "Let's walk through a real example. Say we need a clinical data pipeline. Raw patient records come in with name, national ID, age, consent, and a restricted flag—and they need to route safely to an invalid log, a private hospital vault, or a public research feed.",
    "Following our workflow, we don't write the pipeline first—we lock the theorems in Spec dot lean. Anything reaching the public feed, for any input stream at all, must come from a valid, consented, non-restricted patient, stripped of name and ID. And no record can ever be silently dropped.",

    # Scene 5: Agent Builds the Clinical Data Pipeline (4 brisk spotlight beats)
    "Now the AI agent builds the pipeline in Pipeline dot lean. Patient records enter on the left with all their raw fields.",
    "First, the filter checks age. If age is zero, we route it to the invalid log—nothing gets silently dropped.",
    "Next, the consent router checks privacy. If a patient didn't consent, or the record's restricted, we send it straight to the private hospital vault.",
    "Only valid, consented records hit the anonymizer, which strips out the name and ID before anything reaches the public research feed.",

    # Scene 6: Inside the Agent's Proof (3 crisp beats)
    "Next, the agent proves the locked theorem in Proofs dot lean. Step one: a fusion lemma collapses all four stages into one trace map, tying every public output right back to an original input record.",
    "Step two: split on both guards. Age zero gives invalid audit. Unconsented or restricted gives hospital vault. Neither can equal public research—so both leak paths die by contradiction!",
    "Step three: only the clean branch survives—positive age, consent true, restricted false, anonymized payload. Zero goals left. Verified by Lean's kernel!",

    # Scene 7: When an Agent Refactor Breaks a Rule (2 animated beats)
    "Now imagine six months later, an agent refactors the consent router and accidentally drops the restricted check.",
    "Unit tests might stay green—and the agent can't touch Spec dot lean. So Lean kills the build on the spot and points straight to the broken invariant, before it ever leaves CI.",

    # Scene 8: Complex Async Systems + Rust Production Deployment (2 animated beats)
    "And this scales way past simple flows. Here's a thirteen-node async order gateway with scatter-gather and stateful aggregation—four frozen theorems in Spec dot lean, all proved by the agent: no leaks, no duplicate receipts, zero lost orders, and guaranteed compliance routing.",
    "Best part? This isn't just a proof on paper. That exact verified Lean core compiles through C FFI into a fast, native Rust binary—deployed right into production.",
]


def main() -> None:
    os.makedirs(OUT_DIR, exist_ok=True)
    kokoro = Kokoro(MODEL_PATH, VOICES_PATH)
    for idx, text in enumerate(BEATS):
        out_path = os.path.join(OUT_DIR, f"beat_{idx:02d}.wav")
        samples, sr = kokoro.create(text, voice=VOICE, speed=SPEED, lang="en-us")
        sf.write(out_path, samples, sr)
        print(f"Generated {out_path} ({len(samples)/sr:.2f}s)")


if __name__ == "__main__":
    main()
