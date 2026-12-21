/-!
# Self-Contained Interactive Lean 4 Proof Visualizer — Guóhuà (国画) Theme

Traditional Chinese ink-wash (*guóhuà* / *shuǐmò*) aesthetic on warm *xuānzhǐ* rice paper:
- **Multiple examples**: Simple 7-node Clinical Data Anonymization Pipeline (start here)
  + Advanced 13-node Asynchronous Order & Payment Gateway.
- **Distinct boxless EIP node shapes & mineral base tints** (no boxes!):
  - Source (◎ concentric ring), Filter (◆ diamond), Router (⬡ hexagon),
    Translator/Redactor (● ink drop), Scatter/Splitter (▲ triangle),
    Stateful Buffer/Aggregator (◈ octagon), Output Port (■ traditional seal square).
- **Smoothly curved brushstroke paths** between every component.
- **Mineral pigment halos for proof regions**:
  - Azurite Blue (石青) = Proving now
  - Celadon Jade (石绿) = Already proved / discharged
  - Gamboge Ochre (藤黄) = Excluded / bypassed
  - Cinnabar Vermilion (朱砂) = Where Lean rejects a buggy mutation
-/

namespace Anicut.Tools

def renderProofVisualizer (examplesJson : String) (taxonomyJson : String) : String :=
  htmlHead ++ htmlBodyTop ++ examplesJson ++ htmlBodyMid ++ taxonomyJson ++ htmlBodyEnd
where
  htmlHead : String := "<!DOCTYPE html>
<html lang='en'>
<head>
<meta charset='UTF-8' />
<meta name='viewport' content='width=device-width, initial-scale=1.0' />
<title>anicut — Lean 4 Formal Proof Visualizer</title>
<style>
  :root {
    --paper: #eef2e7;
    --card: #f6f9f1;
    --card-soft: #e1e9d7;
    --ink: #17231b;
    --ink-soft: #44574a;
    --border: #c8d6bf;
    --azurite: #1d5d6e;
    --azurite-soft: rgba(29, 93, 110, 0.12);
    --jade: #1e6b48;
    --jade-soft: rgba(30, 107, 72, 0.13);
    --ochre: #966b22;
    --ochre-soft: rgba(150, 107, 34, 0.12);
    --vermilion: #a83c2c;
    --vermilion-soft: rgba(168, 60, 44, 0.11);
  }
  * { box-sizing: border-box; }
  body {
    margin: 0;
    font-family: 'Noto Serif', Georgia, 'Times New Roman', serif;
    background:
      radial-gradient(ellipse at 12% 0%, rgba(124, 174, 137, 0.22) 0%, transparent 55%),
      radial-gradient(ellipse at 92% 10%, rgba(86, 152, 156, 0.18) 0%, transparent 50%),
      var(--paper);
    color: var(--ink);
    line-height: 1.55;
  }
  header {
    padding: 18px 32px 15px;
    border-bottom: 1px solid var(--border);
    background: rgba(238, 242, 231, 0.94);
    backdrop-filter: blur(8px);
    position: sticky;
    top: 0;
    z-index: 20;
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 14px;
  }
  .brand { display: flex; align-items: center; gap: 14px; }
  .seal {
    width: 40px; height: 40px;
    border-radius: 8px;
    display: flex; align-items: center; justify-content: center;
    flex-shrink: 0;
    box-shadow: 0 1px 4px rgba(22, 78, 54, 0.22);
  }
  .title-block h1 { margin: 0; font-size: 1.36rem; font-weight: 700; }
  .title-block p {
    margin: 2px 0 0; color: var(--ink-soft); font-size: 0.85rem;
    font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
  }
  .badges { display: flex; flex-wrap: wrap; gap: 8px; }
  .badge {
    display: inline-flex; align-items: center; gap: 6px;
    padding: 4px 11px; border-radius: 999px;
    font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
    font-size: 0.76rem; font-weight: 600;
    border: 1px solid var(--border); background: var(--card);
  }
  .badge.jade { border-color: rgba(44, 107, 84, 0.4); color: var(--jade); background: var(--jade-soft); }
  .badge.azurite { border-color: rgba(40, 89, 125, 0.4); color: var(--azurite); background: var(--azurite-soft); }
  .badge.vermilion { border-color: rgba(178, 58, 44, 0.4); color: var(--vermilion); background: var(--vermilion-soft); }

  main {
    max-width: 1400px; margin: 0 auto; padding: 22px 26px 64px;
    display: flex; flex-direction: column; gap: 18px;
  }
  .tabs { display: flex; gap: 8px; border-bottom: 1px solid var(--border); padding-bottom: 10px; }
  .tab-btn {
    padding: 8px 16px; border-radius: 8px; border: 1px solid var(--border);
    background: var(--card); color: var(--ink-soft);
    font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
    font-size: 0.85rem; font-weight: 600; cursor: pointer; transition: all 0.16s ease;
  }
  .tab-btn:hover { color: var(--ink); border-color: var(--azurite); }
  .tab-btn.active { background: var(--azurite-soft); border-color: var(--azurite); color: var(--azurite); }
  .tab-panel { display: none; flex-direction: column; gap: 18px; }
  .tab-panel.active { display: flex; }

  .card {
    background: var(--card); border: 1px solid var(--border); border-radius: 12px;
    padding: 18px 22px; box-shadow: 0 4px 20px rgba(45, 38, 26, 0.06);
  }
  .card h2 {
    margin: 0 0 11px; font-size: 1.05rem; font-weight: 700;
    display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px;
  }
  .subtle {
    color: var(--ink-soft); font-size: 0.84rem;
    font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
  }

  .example-switcher {
    display: grid; grid-template-columns: repeat(auto-fit, minmax(290px, 1fr));
    gap: 12px; margin-bottom: 14px;
  }
  .example-pill {
    padding: 12px 15px; border-radius: 10px; border: 1.5px solid var(--border);
    background: var(--card-soft); text-align: left; cursor: pointer;
    transition: all 0.16s ease;
  }
  .example-pill:hover { border-color: var(--azurite); }
  .example-pill.active {
    border-color: var(--azurite); background: var(--azurite-soft);
    box-shadow: 0 2px 12px rgba(40, 89, 125, 0.12);
  }
  .example-pill .ep-tag {
    font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
    font-size: 0.71rem; font-weight: 700; text-transform: uppercase; letter-spacing: 0.05em;
    color: var(--jade);
  }
  .example-pill .ep-name { font-size: 0.98rem; font-weight: 700; color: var(--ink); margin-top: 2px; }
  .example-pill .ep-desc {
    font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
    font-size: 0.79rem; color: var(--ink-soft); margin-top: 3px;
  }
  .example-pill .ep-flow {
    font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
    font-size: 0.72rem; color: var(--azurite); margin-top: 6px;
    padding-top: 5px; border-top: 1px dashed var(--border);
  }

  .brief-grid {
    display: grid; grid-template-columns: repeat(auto-fit, minmax(340px, 1fr));
    gap: 12px; margin-bottom: 14px;
  }
  .brief-box {
    padding: 13px 15px; border-radius: 10px;
    background: #f7f2e6; border: 1px solid var(--border);
    font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
    font-size: 0.83rem; color: var(--ink);
  }
  .brief-box h3 {
    margin: 0 0 7px; font-family: 'Noto Serif', Georgia, serif;
    font-size: 0.92rem; color: var(--ink);
    display: flex; align-items: center; justify-content: space-between;
  }
  .brief-box p { margin: 0; color: #3a342c; line-height: 1.55; }
  .proof-summary-list { list-style: none; margin: 0; padding: 0; display: flex; flex-direction: column; gap: 7px; }
  .proof-summary-item {
    padding: 7px 10px; border-radius: 7px; background: var(--card);
    border: 1px solid #dfd6c3; border-left: 3px solid var(--jade);
    cursor: pointer; transition: all 0.14s ease;
  }
  .proof-summary-item:hover { border-color: var(--azurite); background: #fbfaf5; }
  .proof-summary-item.active { border-left-color: var(--azurite); background: var(--azurite-soft); }
  .proof-summary-item .psi-title { font-weight: 700; color: var(--ink); font-size: 0.81rem; }
  .proof-summary-item .psi-mech { color: var(--ink-soft); font-size: 0.78rem; margin-top: 2px; line-height: 1.45; }

  .theorem-bar { display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 14px; }
  button.ctrl {
    padding: 7px 13px; border-radius: 8px; border: 1px solid var(--border);
    background: var(--card-soft); color: var(--ink);
    font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
    font-size: 0.82rem; font-weight: 600; cursor: pointer; transition: all 0.15s ease;
  }
  button.ctrl:hover:not(:disabled) { border-color: var(--azurite); background: #eae3d1; }
  button.ctrl:disabled { opacity: 0.4; cursor: not-allowed; }
  button.ctrl.active { border-color: var(--azurite); background: var(--azurite); color: #fbf8f0; }
  button.ctrl.bug-btn { border-color: rgba(178, 58, 44, 0.45); color: var(--vermilion); background: var(--vermilion-soft); }
  button.ctrl.bug-btn.active { background: var(--vermilion); border-color: var(--vermilion); color: #fbf8f0; }

  .claim-box {
    padding: 12px 15px; border-radius: 10px;
    background: var(--card-soft); border: 1px solid var(--border); margin-bottom: 14px;
  }
  .claim-title {
    font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
    font-size: 0.75rem; font-weight: 700; color: var(--azurite);
    text-transform: uppercase; letter-spacing: 0.05em; margin-bottom: 6px;
  }
  pre.code-block {
    margin: 0; padding: 10px 13px; border-radius: 8px;
    background: #f6f2e7; border: 1px solid #dcd3bf;
    font-family: 'JetBrains Mono', ui-monospace, SFMono-Regular, Menlo, monospace;
    font-size: 0.79rem; color: #26221c; overflow-x: auto; white-space: pre-wrap;
  }

  .chain-strip { display: flex; flex-wrap: wrap; align-items: stretch; gap: 8px; margin: 10px 0 14px; }
  .chain-step {
    flex: 1 1 160px; padding: 10px 12px; border-radius: 9px;
    border: 1px solid var(--border); background: var(--card-soft);
    cursor: pointer; transition: all 0.16s ease; text-align: left;
    font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
  }
  .chain-step:hover { border-color: var(--azurite); }
  .chain-step.current { border-color: var(--azurite); background: var(--azurite-soft); }
  .chain-step.done { border-color: rgba(44, 107, 84, 0.45); background: rgba(44, 107, 84, 0.05); }
  .chain-step .cs-num {
    font-family: ui-monospace, monospace; font-size: 0.71rem; font-weight: 700;
    color: var(--azurite); text-transform: uppercase; display: flex; justify-content: space-between;
  }
  .chain-step.done .cs-num { color: var(--jade); }
  .chain-step .cs-title { font-size: 0.82rem; font-weight: 700; color: var(--ink); margin-top: 3px; }
  .chain-step .cs-layer { font-size: 0.73rem; color: var(--ink-soft); margin-top: 2px; }

  .legend-bar {
    display: flex; flex-direction: column; gap: 7px; margin-bottom: 10px;
    font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
    font-size: 0.78rem; color: var(--ink-soft);
  }
  .legend-row { display: flex; flex-wrap: wrap; align-items: center; gap: 14px; }
  .legend-label { font-weight: 700; color: var(--ink); font-size: 0.74rem; text-transform: uppercase; letter-spacing: 0.04em; }
  .legend-item { display: inline-flex; align-items: center; gap: 6px; }
  .dot-swatch { width: 10px; height: 10px; border-radius: 50%; display: inline-block; }
  .dot-swatch.scope { background: var(--azurite); box-shadow: 0 0 0 3px rgba(40, 89, 125, 0.22); }
  .dot-swatch.discharged { background: var(--jade); box-shadow: 0 0 0 3px rgba(44, 107, 84, 0.22); }
  .dot-swatch.excluded { background: var(--ochre); opacity: 0.8; }
  .dot-swatch.bug { background: var(--vermilion); box-shadow: 0 0 0 3px rgba(178, 58, 44, 0.24); }
  .shape-ico { display: inline-block; vertical-align: middle; }

  .svg-wrap {
    width: 100%; overflow-x: auto;
    background: linear-gradient(180deg, #faf6ec 0%, #f1ead8 100%);
    border: 1px solid var(--border); border-radius: 12px; padding: 8px;
  }
  svg#eip-graph { width: 100%; min-width: 820px; height: auto; display: block; }

  /* Boxless EIP Node Glyphs */
  .node-halo { fill: transparent; stroke: transparent; stroke-width: 1.5; transition: all 0.24s ease; }
  .node-glyph { stroke: #faf6ec; stroke-width: 1.8; opacity: 0.62; transition: all 0.24s ease; }
  .node-inner { fill: #faf6ec; pointer-events: none; }

  /* Default base pigment per EIP node type */
  .node-group.kind-source .node-glyph { fill: #3f392f; }
  .node-group.kind-filter .node-glyph { fill: #3b5a78; }
  .node-group.kind-router .node-glyph { fill: #6b4c7a; }
  .node-group.kind-translator .node-glyph { fill: #376b5a; }
  .node-group.kind-splitter .node-glyph { fill: #2b6f7a; }
  .node-group.kind-stateful .node-glyph { fill: #845a35; }
  .node-group.kind-sink .node-glyph { fill: #5e574b; }

  /* Proof-state overrides (keep shape, brighten fill + add ink-wash halo) */
  .node-group.region-scope .node-glyph { fill: var(--azurite); opacity: 1; }
  .node-group.region-scope .node-halo { fill: rgba(40, 89, 125, 0.14); stroke: rgba(40, 89, 125, 0.55); }
  .node-group.region-discharged .node-glyph { fill: var(--jade); opacity: 1; }
  .node-group.region-discharged .node-halo { fill: rgba(44, 107, 84, 0.13); stroke: rgba(44, 107, 84, 0.5); }
  .node-group.region-excluded .node-glyph { fill: var(--ochre); opacity: 0.78; }
  .node-group.region-excluded .node-halo { fill: rgba(159, 109, 37, 0.08); stroke: rgba(159, 109, 37, 0.45); stroke-dasharray: 3 3; }
  .node-group.region-bug .node-glyph { fill: var(--vermilion); opacity: 1; }
  .node-group.region-bug .node-halo { fill: rgba(178, 58, 44, 0.17); stroke: var(--vermilion); stroke-width: 2; }

  .node-title {
    fill: var(--ink); font-family: 'Noto Serif', 'Songti SC', Georgia, serif;
    font-size: 12.8px; font-weight: 700; opacity: 0.68; transition: opacity 0.2s ease, fill 0.2s ease;
  }
  .node-sub {
    fill: var(--ink-soft); font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
    font-size: 10px; opacity: 0.62; transition: opacity 0.2s ease;
  }
  .node-badge {
    font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
    font-size: 9.5px; font-weight: 700; letter-spacing: 0.03em;
  }
  .node-group.region-scope .node-title,
  .node-group.region-discharged .node-title,
  .node-group.region-bug .node-title { opacity: 1; }
  .node-group.region-scope .node-sub,
  .node-group.region-discharged .node-sub,
  .node-group.region-bug .node-sub { opacity: 0.94; }
  .node-group.region-excluded .node-title { opacity: 0.85; fill: var(--ochre); }
  .node-group.region-bug .node-title { fill: var(--vermilion); }

  .edge-path { fill: none; stroke: #b9ae98; stroke-width: 1.8; stroke-linecap: round; opacity: 0.68; transition: all 0.24s ease; }
  .edge-path.region-scope { opacity: 1; stroke: var(--azurite); stroke-width: 2.8; }
  .edge-path.region-discharged { opacity: 0.95; stroke: var(--jade); stroke-width: 2.5; }
  .edge-path.region-excluded { opacity: 0.82; stroke: var(--ochre); stroke-width: 1.9; stroke-dasharray: 5 5; }
  .edge-path.region-bug { opacity: 1; stroke: var(--vermilion); stroke-width: 3.1; }
  .edge-label {
    fill: #7d7362; font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
    font-size: 10.2px; font-style: italic; pointer-events: none;
  }
  .sg-mist { fill: rgba(40, 89, 125, 0.035); stroke: rgba(95, 88, 76, 0.28); stroke-width: 1.25; stroke-dasharray: 4 6; }

  .region-callout {
    margin-top: 12px; padding: 12px 15px; border-radius: 10px;
    background: var(--card-soft); border: 1px solid var(--border);
    display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px;
  }
  .invariant-pill {
    font-family: ui-monospace, monospace; font-size: 0.78rem; padding: 4px 10px;
    border-radius: 7px; background: var(--jade-soft); color: var(--jade);
    border: 1px solid rgba(44, 107, 84, 0.35);
  }

  .grid-2 { display: grid; grid-template-columns: repeat(auto-fit, minmax(420px, 1fr)); gap: 16px; }
  .proof-state-box { display: flex; flex-direction: column; gap: 11px; }
  .hyp-list { display: flex; flex-direction: column; gap: 6px; }
  .hyp-item {
    padding: 7px 11px; border-radius: 7px; background: #f6f2e7;
    border: 1px solid #dcd3bf; border-left: 3px solid var(--azurite);
    font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.78rem; color: var(--ink);
  }
  .goal-box {
    padding: 11px 13px; border-radius: 8px; background: rgba(44, 107, 84, 0.08);
    border: 1px solid rgba(44, 107, 84, 0.35); border-left: 4px solid var(--jade);
    font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.81rem; color: #1b4334;
    white-space: pre-wrap;
  }
  .goal-box.bug-mode {
    background: var(--vermilion-soft); border-color: rgba(178, 58, 44, 0.45); border-left-color: var(--vermilion);
    color: #7c2218;
  }
  .explanation-box {
    padding: 11px 14px; border-radius: 8px; background: var(--azurite-soft);
    border: 1px solid rgba(40, 89, 125, 0.25);
    font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
    font-size: 0.86rem; color: #1d3c54;
  }
  .bug-panel {
    margin-top: 6px; padding: 12px 14px; border-radius: 9px;
    background: var(--vermilion-soft); border: 1px solid rgba(178, 58, 44, 0.42);
    display: none; flex-direction: column; gap: 8px;
  }
  .bug-panel.visible { display: flex; }
  .bug-panel strong { color: var(--vermilion); font-size: 0.88rem; }

  table {
    width: 100%; border-collapse: collapse;
    font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
    font-size: 0.84rem;
  }
  th, td { text-align: left; padding: 10px; border-bottom: 1px solid var(--border); }
  th { color: var(--ink-soft); font-weight: 700; font-size: 0.76rem; text-transform: uppercase; letter-spacing: 0.04em; }
  code {
    font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
    font-size: 0.8rem; background: rgba(95, 88, 76, 0.1);
    padding: 2px 5px; border-radius: 4px; color: #2b4964;
  }
  .pipeline-strip {
    display: flex; flex-wrap: wrap; align-items: center; gap: 10px;
    padding: 14px; border-radius: 10px; background: var(--card-soft); border: 1px solid var(--border);
  }
  .pipe-box { padding: 10px 14px; border-radius: 8px; background: var(--card); border: 1px solid var(--border); font-size: 0.83rem; }
  .pipe-box strong { display: block; color: var(--ink); margin-bottom: 2px; }
  .pipe-box span { color: var(--ink-soft); font-size: 0.75rem; font-family: ui-monospace, monospace; }
  .pipe-arrow { color: var(--azurite); font-weight: 700; font-size: 1.15rem; }
</style>
</head>
"

  htmlBodyTop : String := "<body>
<header>
  <div class='brand'>
    <div class='seal' title='anicut — Formally Verified Stateful Backends'>
      <svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 64 64' width='40' height='40'>
        <rect x='2' y='2' width='60' height='60' rx='13' fill='#1e6346'/>
        <path d='M 8 24 C 20 20.5, 44 20.5, 56 24 L 56 27.5 L 8 27.5 Z' fill='#d8efe2' fill-opacity='0.65'/>
        <path d='M 20.5 35 L 20.5 42 C 20.5 47, 17 50, 15.5 55' fill='none' stroke='#edf5ee' stroke-width='3.2' stroke-linecap='round'/>
        <path d='M 32 35 L 32 56' fill='none' stroke='#edf5ee' stroke-width='3.4' stroke-linecap='round'/>
        <path d='M 43.5 35 L 43.5 42 C 43.5 47, 47 50, 48.5 55' fill='none' stroke='#edf5ee' stroke-width='3.2' stroke-linecap='round'/>
        <path d='M 8 27 L 56 27 L 56 38.5 L 47.2 38.5 L 47.2 34.8 A 3.7 3.7 0 0 0 39.8 34.8 L 39.8 38.5 L 35.7 38.5 L 35.7 34.8 A 3.7 3.7 0 0 0 28.3 34.8 L 28.3 38.5 L 24.2 38.5 L 24.2 34.8 A 3.7 3.7 0 0 0 16.8 34.8 L 16.8 38.5 L 8 38.5 Z' fill='#f4f3ea'/>
      </svg>
    </div>
    <div class='title-block'>
      <h1>anicut — Formal Proof Visualizer</h1>
      <p>Compositional EIP Proof Explorer &amp; Pipeline Region Map</p>
    </div>
  </div>
  <div class='badges'>
    <span class='badge jade'>&#10003; Kernel-Checked &middot; 0 sorry &middot; 0 axioms</span>
    <span class='badge azurite'>3 Pipelines &middot; 10 Formal Proofs</span>
    <span class='badge vermilion'>Lean 4 &rarr; C FFI &rarr; Rust</span>
  </div>
</header>

<main>
  <div class='tabs'>
    <button class='tab-btn active' data-tab='proof-viz'>1. Interactive Proof &amp; Pipeline Regions</button>
    <button class='tab-btn' data-tab='taxonomy'>2. EIP Algebraic Classification &amp; Rust FFI</button>
  </div>

  <section id='tab-proof-viz' class='tab-panel active'>
    <div class='card'>
      <h2>
        <span>Choose a Pipeline Example &amp; Formal Theorem</span>
        <div style='display:flex;gap:8px;'>
          <button class='ctrl' id='btn-prev'>&#9664; Prev Step</button>
          <button class='ctrl' id='btn-next'>Next Step &#9654;</button>
          <button class='ctrl bug-btn' id='btn-bug'>&#9888; Simulate Bug Mutation</button>
        </div>
      </h2>

      <div class='example-switcher' id='example-switcher'></div>

      <div class='brief-grid'>
        <div class='brief-box'>
          <h3>Pipeline Overview <span class='badge azurite' id='brief-node-count'></span></h3>
          <p id='brief-pipeline-text'></p>
        </div>
        <div class='brief-box'>
          <h3>Proofs at a Glance <span class='badge jade' id='brief-proof-count'></span></h3>
          <ul class='proof-summary-list' id='brief-proofs-list'></ul>
        </div>
      </div>

      <div class='theorem-bar' id='theorem-buttons'></div>

      <div class='claim-box'>
        <div class='claim-title' id='claim-header'>Theorem Statement (The Claim)</div>
        <pre class='code-block' id='claim-statement'></pre>
        <div class='subtle' id='claim-meaning' style='margin-top:7px;'></div>
      </div>

      <div class='subtle' style='font-weight:600;margin-bottom:4px;'>Proof Steps (click any step to highlight its pipeline region &amp; Lean proof state):</div>
      <div class='chain-strip' id='chain-strip'></div>

      <div class='legend-bar'>
        <div class='legend-row'>
          <span class='legend-label'>Node Types:</span>
          <span class='legend-item'><svg class='shape-ico' width='14' height='14' viewBox='-10 -10 20 20'><circle r='7' fill='#3f392f'/><circle r='3' fill='#faf6ec'/></svg> Source</span>
          <span class='legend-item'><svg class='shape-ico' width='14' height='14' viewBox='-10 -10 20 20'><polygon points='0,-8 8,0 0,8 -8,0' fill='#3b5a78'/></svg> Filter</span>
          <span class='legend-item'><svg class='shape-ico' width='14' height='14' viewBox='-10 -10 20 20'><polygon points='0,-8 7,-4 7,4 0,8 -7,4 -7,-4' fill='#6b4c7a'/></svg> Router</span>
          <span class='legend-item'><svg class='shape-ico' width='14' height='14' viewBox='-10 -10 20 20'><circle r='7' fill='#376b5a'/></svg> Translator / Redactor</span>
          <span class='legend-item'><svg class='shape-ico' width='14' height='14' viewBox='-10 -10 20 20'><polygon points='0,-8 8,6 -8,6' fill='#2b6f7a'/></svg> Scatter / Splitter</span>
          <span class='legend-item'><svg class='shape-ico' width='14' height='14' viewBox='-10 -10 20 20'><polygon points='-4,-8 4,-8 8,-4 8,4 4,8 -4,8 -8,4 -8,-4' fill='#845a35'/></svg> Stateful (Buffer / Aggregator)</span>
          <span class='legend-item'><svg class='shape-ico' width='14' height='14' viewBox='-10 -10 20 20'><rect x='-6.5' y='-6.5' width='13' height='13' rx='2.5' fill='#5e574b'/></svg> Output Port</span>
        </div>
        <div class='legend-row'>
          <span class='legend-label'>Proof Region:</span>
          <span class='legend-item'><span class='dot-swatch scope'></span> Proving now (Azurite 石青)</span>
          <span class='legend-item'><span class='dot-swatch discharged'></span> Proved / discharged (Jade 石绿)</span>
          <span class='legend-item'><span class='dot-swatch excluded'></span> Excluded / bypassed (Ochre 藤黄)</span>
          <span class='legend-item'><span class='dot-swatch bug'></span> Lean rejects bug (Vermilion 朱砂)</span>
        </div>
      </div>

      <div class='svg-wrap'>
        <svg id='eip-graph' viewBox='0 0 1060 420' xmlns='http://www.w3.org/2000/svg'></svg>
      </div>

      <div class='region-callout'>
        <div>
          <strong id='step-heading' style='font-size:0.96rem;'></strong>
          <span class='subtle' id='step-location' style='margin-left:10px;'></span>
        </div>
        <span class='invariant-pill' id='step-invariant'></span>
      </div>
    </div>

    <div class='grid-2'>
      <div class='card proof-state-box'>
        <h2>Lean Referee State (Known Hypotheses &rarr; Current Goal)</h2>
        <div class='explanation-box' id='step-intuition'></div>
        <div>
          <div class='subtle' style='font-weight:700;margin-bottom:6px;text-transform:uppercase;font-size:0.73rem;'>Known Hypotheses (Context)</div>
          <div class='hyp-list' id='hyp-list'></div>
        </div>
        <div>
          <div class='subtle' style='font-weight:700;margin-bottom:6px;text-transform:uppercase;font-size:0.73rem;'>Goal to Prove (&vdash;)</div>
          <div class='goal-box' id='goal-box'></div>
        </div>
      </div>

      <div class='card proof-state-box'>
        <h2>Actual Lean 4 Proof Code Executed by Kernel <span class='badge jade' id='step-rule-badge'></span></h2>
        <pre class='code-block' id='lean-tactic-code'></pre>
        <div class='bug-panel' id='bug-panel'>
          <strong id='bug-title'></strong>
          <div class='subtle' id='bug-desc' style='color:#7c2218;'></div>
          <pre class='code-block' id='bug-error' style='border-color:rgba(178,58,44,0.45);color:#8f2519;background:#fdf3f1;'></pre>
        </div>
      </div>
    </div>
  </section>

  <section id='tab-taxonomy' class='tab-panel'>
    <div class='card'>
      <h2>Formal Algebraic Classification of Enterprise Integration Patterns</h2>
      <p class='subtle' style='margin:0 0 12px;'>Every EIP component is a <code>Machine I O</code> (<code>State &rarr; I &rarr; State &times; List O</code>), factoring into 7 algebraic classes with compositional proof theorems.</p>
      <table>
        <thead>
          <tr><th>Class</th><th>Algebraic Structure</th><th>Core Combinator</th><th>EIP Patterns</th><th>Status</th></tr>
        </thead>
        <tbody id='taxonomy-tbody'></tbody>
      </table>
    </div>

    <div class='card'>
      <h2>Verified Compilation &amp; Deployment Pipeline (Lean 4 &rarr; C FFI &rarr; Rust)</h2>
      <p class='subtle' style='margin:0 0 14px;'>The formally verified Lean state machines compile to a static library and link directly into the native Rust runtime.</p>
      <div class='pipeline-strip'>
        <div class='pipe-box'><strong>1. Formal Spec &amp; Proofs</strong><span>MedicalPipeline.lean + OrderGateway.lean</span></div>
        <div class='pipe-arrow'>&rarr;</div>
        <div class='pipe-box'><strong>2. C ABI Exports</strong><span>Integration/FFI/OrderGatewayFFI.lean</span></div>
        <div class='pipe-arrow'>&rarr;</div>
        <div class='pipe-box'><strong>3. Static Archive</strong><span>libintegration_Integration.a</span></div>
        <div class='pipe-arrow'>&rarr;</div>
        <div class='pipe-box'><strong>4. C Refcount Shim</strong><span>runtime/csrc/lean_shim.c</span></div>
        <div class='pipe-arrow'>&rarr;</div>
        <div class='pipe-box'><strong>5. Rust Runtime</strong><span>runtime/src/ffi.rs + main.rs</span></div>
      </div>
    </div>
  </section>
</main>

<script>
const EXAMPLES = "

  htmlBodyMid : String := ";
const TAXONOMY = "

  htmlBodyEnd : String := ";

let currentExIdx = 0;
let currentFlowIdx = 0;
let currentStepIdx = 0;
let bugMode = false;

document.querySelectorAll('.tab-btn').forEach(btn => {
  btn.addEventListener('click', () => {
    document.querySelectorAll('.tab-btn').forEach(b => b.classList.remove('active'));
    document.querySelectorAll('.tab-panel').forEach(p => p.classList.remove('active'));
    btn.classList.add('active');
    document.getElementById('tab-' + btn.dataset.tab).classList.add('active');
  });
});

function escapeHtml(str) {
  return String(str).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
}

function glyphMarkup(kind, x, y) {
  switch (kind) {
    case 'source':
      return '<circle class=\"node-halo\" cx=\"' + x + '\" cy=\"' + y + '\" r=\"17\"/>' +
             '<circle class=\"node-glyph\" cx=\"' + x + '\" cy=\"' + y + '\" r=\"9.5\"/>' +
             '<circle class=\"node-inner\" cx=\"' + x + '\" cy=\"' + y + '\" r=\"3.8\"/>';
    case 'filter':
      return '<polygon class=\"node-halo\" points=\"' + x + ',' + (y-19) + ' ' + (x+19) + ',' + y + ' ' + x + ',' + (y+19) + ' ' + (x-19) + ',' + y + '\"/>' +
             '<polygon class=\"node-glyph\" points=\"' + x + ',' + (y-11) + ' ' + (x+11) + ',' + y + ' ' + x + ',' + (y+11) + ' ' + (x-11) + ',' + y + '\"/>';
    case 'router':
      return '<polygon class=\"node-halo\" points=\"' + x + ',' + (y-18) + ' ' + (x+16) + ',' + (y-9) + ' ' + (x+16) + ',' + (y+9) + ' ' + x + ',' + (y+18) + ' ' + (x-16) + ',' + (y+9) + ' ' + (x-16) + ',' + (y-9) + '\"/>' +
             '<polygon class=\"node-glyph\" points=\"' + x + ',' + (y-10.5) + ' ' + (x+9.2) + ',' + (y-5.2) + ' ' + (x+9.2) + ',' + (y+5.2) + ' ' + x + ',' + (y+10.5) + ' ' + (x-9.2) + ',' + (y+5.2) + ' ' + (x-9.2) + ',' + (y-5.2) + '\"/>';
    case 'splitter':
      return '<polygon class=\"node-halo\" points=\"' + x + ',' + (y-19) + ' ' + (x+18) + ',' + (y+13) + ' ' + (x-18) + ',' + (y+13) + '\"/>' +
             '<polygon class=\"node-glyph\" points=\"' + x + ',' + (y-11) + ' ' + (x+10.5) + ',' + (y+8) + ' ' + (x-10.5) + ',' + (y+8) + '\"/>';
    case 'stateful':
      return '<polygon class=\"node-halo\" points=\"' + (x-8) + ',' + (y-17) + ' ' + (x+8) + ',' + (y-17) + ' ' + (x+17) + ',' + (y-8) + ' ' + (x+17) + ',' + (y+8) + ' ' + (x+8) + ',' + (y+17) + ' ' + (x-8) + ',' + (y+17) + ' ' + (x-17) + ',' + (y+8) + ' ' + (x-17) + ',' + (y-8) + '\"/>' +
             '<polygon class=\"node-glyph\" points=\"' + (x-4.5) + ',' + (y-10) + ' ' + (x+4.5) + ',' + (y-10) + ' ' + (x+10) + ',' + (y-4.5) + ' ' + (x+10) + ',' + (y+4.5) + ' ' + (x+4.5) + ',' + (y+10) + ' ' + (x-4.5) + ',' + (y+10) + ' ' + (x-10) + ',' + (y+4.5) + ' ' + (x-10) + ',' + (y-4.5) + '\"/>';
    case 'sink':
      return '<rect class=\"node-halo\" x=\"' + (x-15) + '\" y=\"' + (y-15) + '\" width=\"30\" height=\"30\" rx=\"6\"/>' +
             '<rect class=\"node-glyph\" x=\"' + (x-8.5) + '\" y=\"' + (y-8.5) + '\" width=\"17\" height=\"17\" rx=\"3.2\"/>';
    default: // translator
      return '<circle class=\"node-halo\" cx=\"' + x + '\" cy=\"' + y + '\" r=\"17\"/>' +
             '<circle class=\"node-glyph\" cx=\"' + x + '\" cy=\"' + y + '\" r=\"9.2\"/>';
  }
}

function labelMarkup(n) {
  let tx = n.x, ty = n.y + 30, sy = n.y + 45, by = n.y + 60, anchor = 'middle';
  if (n.labelPos === 'above') {
    ty = n.y - 34; sy = n.y - 19; by = n.y - 50;
  } else if (n.labelPos === 'right') {
    tx = n.x + 22; ty = n.y - 4; sy = n.y + 11; by = n.y + 25; anchor = 'start';
  }
  return '<text class=\"node-title\" x=\"' + tx + '\" y=\"' + ty + '\" text-anchor=\"' + anchor + '\">' + escapeHtml(n.title) + '</text>' +
         '<text class=\"node-sub\" x=\"' + tx + '\" y=\"' + sy + '\" text-anchor=\"' + anchor + '\">' + escapeHtml(n.subtitle) + '</text>' +
         '<text class=\"node-badge\" id=\"badge-' + n.id + '\" x=\"' + tx + '\" y=\"' + by + '\" text-anchor=\"' + anchor + '\"></text>';
}

function buildGraphSvg(graph) {
  const svg = document.getElementById('eip-graph');
  svg.setAttribute('viewBox', '0 0 ' + graph.width + ' ' + graph.height);
  const w = graph.width, h = graph.height;
  let out = '<defs>' +
    '<linearGradient id=\"mist-m1\" x1=\"0\" y1=\"0\" x2=\"0\" y2=\"1\"><stop offset=\"0%\" stop-color=\"#4a5859\" stop-opacity=\"0.09\"/><stop offset=\"100%\" stop-color=\"#4a5859\" stop-opacity=\"0.01\"/></linearGradient>' +
    '<linearGradient id=\"mist-m2\" x1=\"0\" y1=\"0\" x2=\"0\" y2=\"1\"><stop offset=\"0%\" stop-color=\"#6a6456\" stop-opacity=\"0.07\"/><stop offset=\"100%\" stop-color=\"#6a6456\" stop-opacity=\"0\"/></linearGradient>' +
    '<marker id=\"arrow\" viewBox=\"0 0 10 10\" refX=\"8\" refY=\"5\" markerWidth=\"6\" markerHeight=\"6\" orient=\"auto-start-reverse\"><path d=\"M 0 1.5 L 9.5 5 L 0 8.5 z\" fill=\"#a99e87\"/></marker>' +
    '<marker id=\"arrow-scope\" viewBox=\"0 0 10 10\" refX=\"8\" refY=\"5\" markerWidth=\"6.5\" markerHeight=\"6.5\" orient=\"auto-start-reverse\"><path d=\"M 0 1.5 L 9.5 5 L 0 8.5 z\" fill=\"#28597d\"/></marker>' +
    '<marker id=\"arrow-discharged\" viewBox=\"0 0 10 10\" refX=\"8\" refY=\"5\" markerWidth=\"6.5\" markerHeight=\"6.5\" orient=\"auto-start-reverse\"><path d=\"M 0 1.5 L 9.5 5 L 0 8.5 z\" fill=\"#2c6b54\"/></marker>' +
    '<marker id=\"arrow-excluded\" viewBox=\"0 0 10 10\" refX=\"8\" refY=\"5\" markerWidth=\"6\" markerHeight=\"6\" orient=\"auto-start-reverse\"><path d=\"M 0 1.5 L 9.5 5 L 0 8.5 z\" fill=\"#9f6d25\"/></marker>' +
    '<marker id=\"arrow-bug\" viewBox=\"0 0 10 10\" refX=\"8\" refY=\"5\" markerWidth=\"7\" markerHeight=\"7\" orient=\"auto-start-reverse\"><path d=\"M 0 1.5 L 9.5 5 L 0 8.5 z\" fill=\"#b23a2c\"/></marker>' +
    '</defs>';

  // Distant guohua mountain ink wash
  out += '<path d=\"M 0 ' + (h-38) + ' Q ' + Math.round(w*0.16) + ' ' + (h-104) + ', ' + Math.round(w*0.32) + ' ' + (h-64) + ' T ' + Math.round(w*0.64) + ' ' + (h-78) + ' T ' + w + ' ' + (h-88) + ' L ' + w + ' ' + h + ' L 0 ' + h + ' Z\" fill=\"url(#mist-m1)\"/>';
  out += '<path d=\"M 0 ' + (h-20) + ' Q ' + Math.round(w*0.24) + ' ' + (h-62) + ', ' + Math.round(w*0.48) + ' ' + (h-36) + ' T ' + w + ' ' + (h-32) + ' L ' + w + ' ' + h + ' L 0 ' + h + ' Z\" fill=\"url(#mist-m2)\"/>';

  if (graph.groupLabel && graph.groupLabel.length > 0) {
    out += '<rect class=\"sg-mist\" x=\"' + graph.gx + '\" y=\"' + graph.gy + '\" width=\"' + graph.gw + '\" height=\"' + graph.gh + '\" rx=\"44\"/>';
    out += '<text x=\"' + (graph.gx + 22) + '\" y=\"' + (graph.gy + 24) + '\" fill=\"#7b7263\" font-size=\"11\" font-style=\"italic\" font-family=\"Georgia, serif\">' + escapeHtml(graph.groupLabel) + '</text>';
  }

  graph.edges.forEach(e => {
    out += '<path id=\"' + e.id + '\" class=\"edge-path\" d=\"' + e.d + '\" marker-end=\"url(#arrow)\"/>';
    if (e.label && e.label.length > 0) {
      out += '<text class=\"edge-label\" x=\"' + e.lx + '\" y=\"' + e.ly + '\">' + escapeHtml(e.label) + '</text>';
    }
  });

  graph.nodes.forEach(n => {
    out += '<g id=\"' + n.id + '\" class=\"node-group kind-' + n.kind + '\">' +
           glyphMarkup(n.kind, n.x, n.y) +
           labelMarkup(n) +
           '</g>';
  });

  svg.innerHTML = out;
}

function renderExampleSwitcher() {
  const wrap = document.getElementById('example-switcher');
  wrap.innerHTML = '';
  EXAMPLES.forEach((ex, idx) => {
    const b = document.createElement('button');
    b.className = 'example-pill' + (idx === currentExIdx ? ' active' : '');
    b.innerHTML =
      '<div class=\"ep-tag\">' + escapeHtml(ex.tag) + '</div>' +
      '<div class=\"ep-name\">' + escapeHtml(ex.title) + '</div>' +
      '<div class=\"ep-desc\">' + escapeHtml(ex.description) + '</div>' +
      '<div class=\"ep-flow\">' + escapeHtml(ex.flowSummary) + '</div>';
    b.onclick = () => {
      currentExIdx = idx;
      currentFlowIdx = 0;
      currentStepIdx = 0;
      bugMode = false;
      buildGraphSvg(EXAMPLES[currentExIdx].graph);
      renderExampleSwitcher();
      renderPipelineBrief();
      renderTheoremButtons();
      renderProofStep();
    };
    wrap.appendChild(b);
  });
}

function renderPipelineBrief() {
  const ex = EXAMPLES[currentExIdx];
  document.getElementById('brief-node-count').textContent = ex.graph.nodes.length + ' nodes';
  document.getElementById('brief-proof-count').textContent = ex.flows.length + ' theorems';
  document.getElementById('brief-pipeline-text').textContent = ex.pipelineBrief;

  const list = document.getElementById('brief-proofs-list');
  list.innerHTML = '';
  ex.flows.forEach((pf, idx) => {
    const li = document.createElement('li');
    li.className = 'proof-summary-item' + (idx === currentFlowIdx ? ' active' : '');
    li.innerHTML =
      '<div class=\"psi-title\">' + escapeHtml(pf.shortTitle) + ' &mdash; <code>' + escapeHtml(pf.theoremName) + '</code></div>' +
      '<div class=\"psi-mech\">' + escapeHtml(pf.proofBrief) + '</div>';
    li.onclick = () => {
      currentFlowIdx = idx;
      currentStepIdx = 0;
      bugMode = false;
      renderPipelineBrief();
      renderTheoremButtons();
      renderProofStep();
    };
    list.appendChild(li);
  });
}

function renderTheoremButtons() {
  const ex = EXAMPLES[currentExIdx];
  const wrap = document.getElementById('theorem-buttons');
  wrap.innerHTML = '';
  ex.flows.forEach((pf, idx) => {
    const b = document.createElement('button');
    b.className = 'ctrl' + (idx === currentFlowIdx ? ' active' : '');
    b.textContent = pf.shortTitle;
    b.onclick = () => {
      currentFlowIdx = idx;
      currentStepIdx = 0;
      bugMode = false;
      renderPipelineBrief();
      renderTheoremButtons();
      renderProofStep();
    };
    wrap.appendChild(b);
  });
}

function setEdgeState(el, state) {
  el.classList.remove('region-scope', 'region-discharged', 'region-excluded', 'region-bug');
  if (state === 'scope') { el.classList.add('region-scope'); el.setAttribute('marker-end', 'url(#arrow-scope)'); }
  else if (state === 'discharged') { el.classList.add('region-discharged'); el.setAttribute('marker-end', 'url(#arrow-discharged)'); }
  else if (state === 'excluded') { el.classList.add('region-excluded'); el.setAttribute('marker-end', 'url(#arrow-excluded)'); }
  else if (state === 'bug') { el.classList.add('region-bug'); el.setAttribute('marker-end', 'url(#arrow-bug)'); }
  else { el.setAttribute('marker-end', 'url(#arrow)'); }
}

function renderProofStep() {
  const pf = EXAMPLES[currentExIdx].flows[currentFlowIdx];
  const st = pf.steps[currentStepIdx];
  const maxIdx = pf.steps.length - 1;

  document.getElementById('claim-header').textContent = 'Theorem Statement (The Claim) — ' + pf.theoremName;
  document.getElementById('claim-statement').textContent = pf.statement;
  document.getElementById('claim-meaning').textContent = pf.meaning;

  document.getElementById('btn-prev').disabled = currentStepIdx === 0;
  document.getElementById('btn-next').disabled = currentStepIdx === maxIdx;

  const bugBtn = document.getElementById('btn-bug');
  const hasBug = Boolean(st.bugTitle && st.bugTitle.length > 0);
  bugBtn.disabled = !hasBug;
  if (!hasBug) bugMode = false;
  bugBtn.classList.toggle('active', bugMode);
  bugBtn.innerHTML = bugMode ? '&#10005; Exit Bug Simulation' : '&#9888; Simulate Bug Mutation';

  const chainEl = document.getElementById('chain-strip');
  chainEl.innerHTML = '';
  pf.steps.forEach((s, idx) => {
    const div = document.createElement('button');
    div.className = 'chain-step' + (idx === currentStepIdx ? ' current' : (idx < currentStepIdx ? ' done' : ''));
    div.innerHTML =
      '<div class=\"cs-num\"><span>Step ' + (idx + 1) + '</span><span>' + (idx < currentStepIdx ? '&#10003;' : escapeHtml(s.layerTag)) + '</span></div>' +
      '<div class=\"cs-title\">' + escapeHtml(s.title) + '</div>' +
      '<div class=\"cs-layer\">' + escapeHtml(s.method) + '</div>';
    div.onclick = () => {
      currentStepIdx = idx;
      bugMode = false;
      renderProofStep();
    };
    chainEl.appendChild(div);
  });

  const scopeNodes = new Set(st.scopeNodes);
  const dischNodes = new Set(st.dischargedNodes);
  const exclNodes = new Set(st.excludedNodes);
  const bugNodes = new Set(bugMode ? st.bugNodes : []);

  document.querySelectorAll('.node-group').forEach(el => {
    el.classList.remove('region-scope', 'region-discharged', 'region-excluded', 'region-bug');
    const badge = document.getElementById('badge-' + el.id);
    if (badge) { badge.textContent = ''; badge.setAttribute('fill', '#5f584c'); }

    if (bugNodes.has(el.id)) {
      el.classList.add('region-bug');
      if (badge) { badge.textContent = '✗ PROOF FAILS'; badge.setAttribute('fill', '#b23a2c'); }
    } else if (scopeNodes.has(el.id)) {
      el.classList.add('region-scope');
      if (badge) { badge.textContent = '● PROVING'; badge.setAttribute('fill', '#28597d'); }
    } else if (dischNodes.has(el.id)) {
      el.classList.add('region-discharged');
      if (badge) { badge.textContent = '✓ PROVED'; badge.setAttribute('fill', '#2c6b54'); }
    } else if (exclNodes.has(el.id)) {
      el.classList.add('region-excluded');
      if (badge) { badge.textContent = '⊘ EXCLUDED'; badge.setAttribute('fill', '#9f6d25'); }
    }
  });

  const scopeEdges = new Set(st.scopeEdges);
  const dischEdges = new Set(st.dischargedEdges);
  const exclEdges = new Set(st.excludedEdges);
  const bugEdges = new Set(bugMode ? st.bugEdges : []);

  document.querySelectorAll('.edge-path').forEach(el => {
    if (bugEdges.has(el.id)) setEdgeState(el, 'bug');
    else if (scopeEdges.has(el.id)) setEdgeState(el, 'scope');
    else if (dischEdges.has(el.id)) setEdgeState(el, 'discharged');
    else if (exclEdges.has(el.id)) setEdgeState(el, 'excluded');
    else setEdgeState(el, null);
  });

  document.getElementById('step-heading').textContent = 'Step ' + (currentStepIdx + 1) + ': ' + st.title;
  document.getElementById('step-location').innerHTML = '<code>' + escapeHtml(st.location) + '</code>';
  document.getElementById('step-invariant').textContent = st.invariantLabel;
  document.getElementById('step-intuition').textContent = st.intuition;
  document.getElementById('step-rule-badge').textContent = st.method;
  document.getElementById('lean-tactic-code').textContent = st.leanCode;

  const hypEl = document.getElementById('hyp-list');
  hypEl.innerHTML = st.hypotheses.map(h => '<div class=\"hyp-item\">' + escapeHtml(h) + '</div>').join('');

  const goalEl = document.getElementById('goal-box');
  goalEl.classList.toggle('bug-mode', bugMode);
  goalEl.textContent = bugMode ? ('REJECTED BY LEAN KERNEL:\\n' + st.bugError) : st.goal;

  const bugPanel = document.getElementById('bug-panel');
  bugPanel.classList.toggle('visible', bugMode && hasBug);
  if (hasBug) {
    document.getElementById('bug-title').textContent = 'Simulated Code Bug: ' + st.bugTitle;
    document.getElementById('bug-desc').textContent = st.bugDesc;
    document.getElementById('bug-error').textContent = st.bugError;
  }
}

function renderTaxonomy() {
  const tbody = document.getElementById('taxonomy-tbody');
  tbody.innerHTML = TAXONOMY.map(t =>
    '<tr>' +
      '<td><strong>' + escapeHtml(t.className) + '</strong></td>' +
      '<td><code>' + escapeHtml(t.algebra) + '</code></td>' +
      '<td><code>' + escapeHtml(t.combinator) + '</code></td>' +
      '<td>' + escapeHtml(t.patterns) + '</td>' +
      '<td><span class=\"badge jade\">' + escapeHtml(t.status) + '</span></td>' +
    '</tr>'
  ).join('');
}

document.getElementById('btn-prev').onclick = () => {
  if (currentStepIdx > 0) { currentStepIdx--; bugMode = false; renderProofStep(); }
};
document.getElementById('btn-next').onclick = () => {
  const maxIdx = EXAMPLES[currentExIdx].flows[currentFlowIdx].steps.length - 1;
  if (currentStepIdx < maxIdx) { currentStepIdx++; bugMode = false; renderProofStep(); }
};
document.getElementById('btn-bug').onclick = () => {
  bugMode = !bugMode;
  renderProofStep();
};

buildGraphSvg(EXAMPLES[currentExIdx].graph);
renderExampleSwitcher();
renderPipelineBrief();
renderTheoremButtons();
renderProofStep();
renderTaxonomy();
</script>
</body>
</html>
"

end Anicut.Tools
