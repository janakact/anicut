# Anicut Website & Content Style Guide

Follow these rules whenever editing or extending the Anicut website (`docs/index.html`, `docs/examples.html`, `docs/assets/molecule-graph.js`).

## 1. Brand & Product Positioning
- Always capitalize **`Anicut`** in headings, navigation, prose, and page titles (keep lowercase only in code identifiers, commands, and URLs).
- Stay anchored to the core idea: **Anicut lets you write the critical rules your backend must never break in Lean, prove the code obeys them for every possible input (including across multiple versions of the code), and run the verified core in Rust.**
- Do not lead sections with marketing buzzwords like "rapid updates" or "rapid iterations". Multi-version theorems *enable* faster updates, but the product capability is **writing theorems across multiple versions of the code to ensure updates do not break**.
- Keep example descriptions clearly about the concrete example, explicitly prefixed with **`Example:`** and placed **below** the graph (not mixed into product copy or overlaid on top of visuals).

## 2. Language & Terminology
- **Never use em-dashes** (`—` or `&mdash;`). Use periods, colons, or commas.
- Use **vertex** / **vertices** when referring to points in the proof graph (never "dots" or "stars").
- Use plain, everyday human language. Avoid cryptic compiler jargon when simpler terms work.
- Show exact Lean theorems cleanly alongside a plain-English explanation of what they mean.

## 3. Visual & Layout Rules
- **Full dark theme** (`#090b0f`) consistently across all sections and pages. Never switch from dark to white mid-scroll.
- **Never overlap text.** Do not place large background numbers behind headings, and do not float text boxes on top of 3D graphs.
- **Borderless, full-screen landing graph:** Do not wrap the home page graph in a cramped box or border. On desktop, place the title and theorem legend on the left and let the 3D graph fill the remaining screen cleanly on the right. On mobile, stack cleanly so nothing covers the graph.
- **Zero layout shift on hover:** Lock heights on legend lists and hover notes so sliding across theorems never causes vertical oscillation.
- **Large, readable text & minimal pacing:** Keep text generous and uncluttered, revealing ideas one at a time on scroll with smooth transitions on both desktop and mobile (respecting `prefers-reduced-motion`).

## 4. 3D Proof Graph Rules
- **Default example on landing:** Bank Ledger (not the Maze game).
- **One example at a time:** Use sideways carousel controls to step between individual examples. Do not include a combined "Full System" graph.
- **Every vertex color in the graph must appear in the legend** (no unexplained colors):
  - Green (`#10b981`): Theorem
  - Magenta (`#d946ef`): Upgrade
  - Yellow (`#f59e0b`): System
  - Muted Red (`#c85a6a`): External (do not append `[External]` text to hover labels; the muted red color already identifies them)
- **Tiny glowing vertices:** Keep vertices small with a soft glow (never large chunky spheres).
- **Thin directed edges:** Keep idle edges thin with small arrowheads showing dependency direction (`source -> target`); make highlighted edges and arrowheads somewhat thicker when a theorem is hovered. Keep moving pulses along edges subtle and lightly visible.
- **Hover-only labels:** Hide labels by default; show softly translucent labels only when a vertex or legend item is hovered.
- **Never hijack page scroll:** Normal mouse-wheel scrolling over the 3D graph must always scroll the page; reserve canvas zoom for pinch or `Ctrl`/`Cmd` + scroll.
