// Super-colorful 3D Ball-and-Stick Molecule Graph Renderer for Anicut Lean 4 Proof Graphs.
// Zero external dependencies; runs at 60fps on desktop and mobile with touch rotation,
// 3D specular-shaded atoms, glossy covalent bonds, and interactive theorem-legend highlighting.

(function () {
  const ATOM_STYLES = {
    theorem:   { label: 'Theorem',          hi: '#d1fae5', mid: '#10b981', lo: '#065f46', glow: 'rgba(16, 185, 129, 0.55)', bond: '#34d399' },
    migration: { label: 'Upgrade',          hi: '#fae8ff', mid: '#d946ef', lo: '#701a75', glow: 'rgba(217, 70, 239, 0.58)', bond: '#e879f9' },
    system:    { label: 'System',           hi: '#fef9c3', mid: '#f59e0b', lo: '#92400e', glow: 'rgba(251, 191, 36, 0.56)', bond: '#fbbf24' },
    external:  { label: 'External',         hi: '#f2c6cc', mid: '#c85a6a', lo: '#6e2431', glow: 'rgba(200, 90, 106, 0.36)', bond: '#c46b78' },
    core:      { label: 'External',         hi: '#f2c6cc', mid: '#c85a6a', lo: '#6e2431', glow: 'rgba(200, 90, 106, 0.36)', bond: '#c46b78' }
  };

  function buildSubgraph(raw, domain) {
    const allById = new Map(raw.nodes.map(n => [n.id, n]));
    const outAdj = new Map(raw.nodes.map(n => [n.id, new Set()]));
    for (const l of raw.links) {
      if (outAdj.has(l.source) && allById.has(l.target)) {
        outAdj.get(l.source).add(l.target);
      }
    }

    let keptIds = new Set();
    if (!domain || domain === 'all') {
      for (const n of raw.nodes) keptIds.add(n.id);
    } else {
      const seeds = raw.nodes.filter(n => n.domain === domain);
      const q = seeds.map(n => n.id);
      for (const s of q) keptIds.add(s);
      while (q.length) {
        const cur = q.shift();
        for (const nxt of (outAdj.get(cur) || [])) {
          if (!keptIds.has(nxt)) {
            keptIds.add(nxt);
            q.push(nxt);
          }
        }
      }
    }

    const nodes = raw.nodes.filter(n => keptIds.has(n.id)).map((n, i) => ({
      ...n,
      layer: typeof n.layer === 'number' ? n.layer : (n.kind === 'theorem' ? 3 : n.kind === 'migration' ? 2 : n.kind === 'system' ? 1 : 0),
      radius: n.kind === 'system' ? 4.8 : n.kind === 'migration' ? 4.4 : n.kind === 'theorem' ? 4.2 : n.kind === 'external' ? 4.0 : 3.5,
      x: 0, y: 0, z: 0, vx: 0, vy: 0, vz: 0, _idx: i
    }));
    const idSet = new Set(nodes.map(n => n.id));
    const rawSubLinks = raw.links
      .filter(l => idSet.has(l.source) && idSet.has(l.target) && l.source !== l.target)
      .map(l => ({ source: l.source, target: l.target }));

    // Transitive reduction on the subgraph DAG so higher-order architectural layers stay crisp
    // (preserves exact reachability while removing redundant direct shortcuts across intermediate layers)
    const subAdj = new Map(nodes.map(n => [n.id, new Set()]));
    for (const l of rawSubLinks) subAdj.get(l.source).add(l.target);

    function reachableIndirect(src, dst) {
      const seen = new Set();
      const q = [];
      for (const nxt of (subAdj.get(src) || [])) {
        if (nxt !== dst) { seen.add(nxt); q.push(nxt); }
      }
      while (q.length) {
        const cur = q.shift();
        if (cur === dst) return true;
        for (const nxt of (subAdj.get(cur) || [])) {
          if (!seen.has(nxt)) { seen.add(nxt); q.push(nxt); }
        }
      }
      return false;
    }

    const links = rawSubLinks.filter(l => !reachableIndirect(l.source, l.target));

    // Stratified 3D architectural layout with gentle helical vertical stagger per tier
    // so vertices never flatten into an edge-on pancake or eclipse each other when rotating.
    // Top Apex: Contract (ctr-*) -> Layer 3 (Laws) -> Layer 2 (Combinators/Migrations)
    // -> Layer 1 (Core Systems) -> Layer 0 (Bottom: External Foundations)
    const layerY = { 4: -138, 3: -76, 2: -10, 1: 56, 0: 122 };
    function effLayer(n) {
      if (n.id && n.id.startsWith('ctr-')) return 4;
      return Math.max(0, Math.min(3, n.layer));
    }

    const byLayer = new Map([[0, []], [1, []], [2, []], [3, []], [4, []]]);
    for (const n of nodes) {
      n._effLayer = effLayer(n);
      byLayer.get(n._effLayer).push(n);
    }

    for (const [lvl, group] of byLayer.entries()) {
      const m = Math.max(1, group.length);
      const ringR = m === 1 ? 0 : Math.min(165, 86 + m * 16);
      const phaseOffset = lvl * 1.18 + 0.35;
      group.forEach((n, idx) => {
        const ang = phaseOffset + (2 * Math.PI * idx) / m;
        // Subtle helical vertical stagger inside each tier prevents front/back eclipsing
        const staggerY = m <= 1 ? 0 : ((idx % 2 === 0 ? -1 : 1) * 14);
        n._targetY = (layerY[lvl] ?? 0) + staggerY;
        n.x = ringR * Math.cos(ang);
        n.z = ringR * Math.sin(ang);
        n.y = n._targetY;
      });
    }

    const count = Math.max(1, nodes.length);
    const byId = new Map(nodes.map(n => [n.id, n]));
    const idealBond = nodes.length <= 12 ? 116 : 104;
    const repulse = nodes.length <= 12 ? 16500 : 14500;

    for (let iter = 0; iter < 160; iter++) {
      // Strong 3D repulsion between all vertices (extra boost between same-tier neighbors)
      for (let i = 0; i < nodes.length; i++) {
        for (let j = i + 1; j < nodes.length; j++) {
          const a = nodes[i], b = nodes[j];
          const dx = b.x - a.x || 0.01;
          const dy = b.y - a.y || 0.01;
          const dz = b.z - a.z || 0.01;
          const d2 = dx * dx + dy * dy + dz * dz + 140;
          const d = Math.sqrt(d2);
          const sameTierBoost = a._effLayer === b._effLayer ? 1.45 : 1.0;
          const f = (repulse * sameTierBoost) / d2;
          const fx = (dx / d) * f, fy = (dy / d) * f * 0.32, fz = (dz / d) * f;
          a.vx -= fx; a.vy -= fy; a.vz -= fz;
          b.vx += fx; b.vy += fy; b.vz += fz;
        }
      }
      // Directed dependency springs
      for (const l of links) {
        const a = byId.get(l.source), b = byId.get(l.target);
        const dx = b.x - a.x, dy = b.y - a.y, dz = b.z - a.z;
        const d = Math.sqrt(dx * dx + dy * dy + dz * dz) || 1;
        const diff = (d - idealBond) * 0.045;
        const fx = (dx / d) * diff, fy = (dy / d) * diff * 0.25, fz = (dz / d) * diff;
        a.vx += fx; a.vy += fy; a.vz += fz;
        b.vx -= fx; b.vy -= fy; b.vz -= fz;
      }
      // Vertical architectural tier alignment + gentle horizontal centering + damping
      for (const n of nodes) {
        n.vx = (n.vx - n.x * 0.011) * 0.78;
        n.vy = (n.vy + (n._targetY - n.y) * 0.14) * 0.72;
        n.vz = (n.vz - n.z * 0.011) * 0.78;
        n.x += n.vx; n.y += n.vy; n.z += n.vz;
      }
    }

    // Center the finished graph at (0, 0, 0) and compute its bounding radius
    let mx = 0, my = 0, mz = 0;
    for (const n of nodes) { mx += n.x; my += n.y; mz += n.z; }
    mx /= count; my /= count; mz /= count;
    let maxR = 1;
    for (const n of nodes) {
      n.x -= mx; n.y -= my; n.z -= mz;
      const d = Math.hypot(n.x, n.y, n.z);
      if (d > maxR) maxR = d;
    }

    // Pick the clearest initial viewing yaw (rotY) that maximizes minimum 2D separation
    const defaultRotX = 0.18;
    let bestRotY = 0.58;
    let bestMinD = -1;
    const cx0 = Math.cos(defaultRotX), sx0 = Math.sin(defaultRotX);
    for (let k = 0; k < 24; k++) {
      const candY = (k * Math.PI * 2) / 24;
      const cy0 = Math.cos(candY), sy0 = Math.sin(candY);
      const pts = nodes.map(n => {
        const x1 = n.x * cy0 - n.z * sy0;
        const z1 = n.x * sy0 + n.z * cy0;
        const y2 = n.y * cx0 - z1 * sx0;
        const z2 = n.y * sx0 + z1 * cx0;
        const persp = 3.2 / (3.2 + z2 / maxR + 0.45);
        return { px: (x1 / maxR) * persp, py: (y2 / maxR) * persp };
      });
      let minD = Infinity;
      for (let i = 0; i < pts.length; i++) {
        for (let j = i + 1; j < pts.length; j++) {
          const d = Math.hypot(pts[i].px - pts[j].px, pts[i].py - pts[j].py);
          if (d < minD) minD = d;
        }
      }
      if (minD > bestMinD) {
        bestMinD = minD;
        bestRotY = candY;
      }
    }

    return { nodes, links, maxR, bestRotY, defaultRotX };
  }

  function createMoleculeViewer(options) {
    const { canvas, container, rawGraph, domain = 'all', fillRatio = 0.42, onFocusChange } = options;
    const ctx = canvas.getContext('2d');
    const reducedMotion = window.matchMedia('(prefers-reduced-motion: reduce)').matches;

    let currentDomain = domain;
    let model = buildSubgraph(rawGraph, currentDomain);
    let byId = new Map();
    let outAdj = new Map();
    let inAdj = new Map();

    function indexModel() {
      byId = new Map(model.nodes.map(n => [n.id, n]));
      outAdj = new Map(model.nodes.map(n => [n.id, new Set()]));
      inAdj = new Map(model.nodes.map(n => [n.id, new Set()]));
      for (const l of model.links) {
        outAdj.get(l.source).add(l.target);
        inAdj.get(l.target).add(l.source);
      }
    }
    indexModel();

    let rotY = model.bestRotY, rotX = model.defaultRotX, targetRotY = null, targetRotX = null;
    let zoom = 1.0, autoSpin = !reducedMotion;
    let dragging = false, lx = 0, ly = 0;
    let hoveredId = null, lockedId = null;
    let hiNodes = new Set(), hiLinks = new Set();
    let projected = new Map();

    function computeHighlights() {
      const focusId = hoveredId || lockedId;
      hiNodes = new Set();
      hiLinks = new Set();
      if (focusId && byId.has(focusId)) {
        const q = [focusId];
        hiNodes.add(focusId);
        while (q.length) {
          const cur = q.shift();
          for (const nxt of (outAdj.get(cur) || [])) {
            if (!hiNodes.has(nxt)) { hiNodes.add(nxt); q.push(nxt); }
          }
        }
        for (const inc of (inAdj.get(focusId) || [])) hiNodes.add(inc);
        for (const l of model.links) {
          if (hiNodes.has(l.source) && hiNodes.has(l.target)) hiLinks.add(l);
        }
      }
      if (onFocusChange) {
        const node = focusId ? byId.get(focusId) : null;
        const deps = node ? [...hiNodes].filter(id => id !== node.id).map(id => byId.get(id)).filter(Boolean) : [];
        onFocusChange(node, deps, lockedId);
      }
    }

    function rotateToward(node) {
      if (!node) return;
      const magXZ = Math.hypot(node.x, node.z) || 1;
      targetRotY = Math.atan2(node.x, node.z);
      targetRotX = Math.max(-0.9, Math.min(0.9, -Math.atan2(node.y, magXZ) * 0.55));
    }

    function resize() {
      const dpr = Math.min(window.devicePixelRatio || 1, 2);
      const w = container.clientWidth || 520;
      const h = container.clientHeight || 400;
      canvas.width = Math.floor(w * dpr);
      canvas.height = Math.floor(h * dpr);
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    }
    resize();
    window.addEventListener('resize', resize);

    function hitTest(clientX, clientY) {
      const rect = canvas.getBoundingClientRect();
      const px = clientX - rect.left;
      const py = clientY - rect.top;
      let best = null, bestZ = Infinity;
      for (const n of model.nodes) {
        const p = projected.get(n.id);
        if (!p) continue;
        const dist = Math.hypot(px - p.sx, py - p.sy);
        if (dist <= p.r + 11 && p.z < bestZ) {
          best = n;
          bestZ = p.z;
        }
      }
      return best;
    }

    canvas.addEventListener('pointerdown', e => {
      dragging = true;
      autoSpin = false;
      targetRotY = null;
      targetRotX = null;
      lx = e.clientX;
      ly = e.clientY;
      canvas.setPointerCapture(e.pointerId);
    });
    canvas.addEventListener('pointerup', e => {
      const moved = Math.hypot(e.clientX - lx, e.clientY - ly);
      dragging = false;
      if (moved < 5) {
        const hit = hitTest(e.clientX, e.clientY);
        lockedId = hit ? (lockedId === hit.id ? null : hit.id) : null;
        if (hit && lockedId) rotateToward(hit);
        computeHighlights();
      }
    });
    canvas.addEventListener('pointermove', e => {
      if (dragging) {
        rotY += (e.clientX - lx) * 0.0085;
        rotX = Math.max(-1.25, Math.min(1.25, rotX + (e.clientY - ly) * 0.0085));
        lx = e.clientX;
        ly = e.clientY;
        return;
      }
      const hit = hitTest(e.clientX, e.clientY);
      const nextId = hit ? hit.id : null;
      if (nextId !== hoveredId) {
        hoveredId = nextId;
        canvas.style.cursor = nextId ? 'pointer' : 'grab';
        computeHighlights();
      }
    });
    canvas.addEventListener('wheel', e => {
      // Never hijack normal page scrolling; zoom only on pinch or Ctrl/Cmd + scroll
      if (!e.ctrlKey && !e.metaKey) return;
      e.preventDefault();
      zoom = Math.max(0.62, Math.min(1.9, zoom - e.deltaY * 0.002));
    }, { passive: false });

    function project(n, w, h) {
      const cy = Math.cos(rotY), sy = Math.sin(rotY);
      const cx = Math.cos(rotX), sx = Math.sin(rotX);
      const x1 = n.x * cy - n.z * sy;
      const z1 = n.x * sy + n.z * cy;
      const y2 = n.y * cx - z1 * sx;
      const z2 = n.y * sx + z1 * cx;

      // Normalize by actual 3D bounding radius so the graph genuinely fills the canvas
      const normX = x1 / model.maxR;
      const normY = y2 / model.maxR;
      const normZ = z2 / model.maxR;
      const halfSpan = Math.min(w, h) * fillRatio * zoom;
      const persp = 3.2 / (3.2 + normZ + 0.45);
      return {
        sx: w / 2 + normX * halfSpan * persp,
        sy: h / 2 + normY * halfSpan * persp,
        z: z2,
        scale: persp,
        r: Math.max(2.6, n.radius * (0.72 + 0.38 * persp))
      };
    }

    let tick = 0;
    let alive = true;

    function draw() {
      if (!alive) return;
      tick += 0.022;

      if (targetRotY !== null) {
        rotY += (targetRotY - rotY) * 0.09;
        rotX += (targetRotX - rotX) * 0.09;
        if (Math.abs(targetRotY - rotY) < 0.006 && Math.abs(targetRotX - rotX) < 0.006) {
          targetRotY = null;
          targetRotX = null;
        }
      } else if (autoSpin) {
        rotY += 0.0045;
      }

      const w = container.clientWidth || 520;
      const h = container.clientHeight || 400;
      ctx.clearRect(0, 0, w, h);

      // Subtle radial coordinate grid spanning the open 3D space
      const gridStep = 40;
      const cx0 = w / 2, cy0 = h / 2;
      const gridR = Math.max(w, h) * 0.56;
      ctx.save();
      const gridMask = ctx.createRadialGradient(cx0, cy0, gridR * 0.1, cx0, cy0, gridR);
      gridMask.addColorStop(0, 'rgba(148, 163, 184, 0.08)');
      gridMask.addColorStop(0.7, 'rgba(148, 163, 184, 0.035)');
      gridMask.addColorStop(1, 'rgba(148, 163, 184, 0)');
      ctx.strokeStyle = gridMask;
      ctx.lineWidth = 1;
      for (let gx = cx0 % gridStep; gx < w; gx += gridStep) {
        ctx.beginPath(); ctx.moveTo(gx, cy0 - gridR); ctx.lineTo(gx, cy0 + gridR); ctx.stroke();
      }
      for (let gy = cy0 % gridStep; gy < h; gy += gridStep) {
        ctx.beginPath(); ctx.moveTo(cx0 - gridR, gy); ctx.lineTo(cx0 + gridR, gy); ctx.stroke();
      }
      ctx.restore();

      projected = new Map();
      for (const n of model.nodes) projected.set(n.id, project(n, w, h));

      const focusId = hoveredId || lockedId;

      // Build depth-sorted draw queue (bonds + atoms interleaved by z for authentic 3D molecule overlap!)
      const items = [];
      for (const l of model.links) {
        const a = projected.get(l.source), b = projected.get(l.target);
        if (!a || !b) continue;
        items.push({ type: 'bond', z: (a.z + b.z) / 2, l, a, b });
      }
      for (const n of model.nodes) {
        const p = projected.get(n.id);
        items.push({ type: 'atom', z: p.z, n, p });
      }
      items.sort((u, v) => v.z - u.z);

      // Collect hover labels so we can resolve 2D box collisions cleanly after all vertices draw
      const pendingLabels = [];

      for (const item of items) {
        if (item.type === 'bond') {
          const { l, a, b } = item;
          const isHi = hiLinks.has(l);
          const dimmed = focusId && !isHi;
          const srcNode = byId.get(l.source);
          const dstNode = byId.get(l.target);
          const colA = (ATOM_STYLES[srcNode.kind] || ATOM_STYLES.core).bond;
          const colB = (ATOM_STYLES[dstNode.kind] || ATOM_STYLES.core).bond;

          const grad = ctx.createLinearGradient(a.sx, a.sy, b.sx, b.sy);
          grad.addColorStop(0, colA);
          grad.addColorStop(1, colB);

          ctx.save();
          ctx.lineCap = 'round';
          // Delicate thin directed edge (source -> target); highlighted edges become clearly thicker
          const dxE = b.sx - a.sx;
          const dyE = b.sy - a.sy;
          const distE = Math.hypot(dxE, dyE) || 1;
          const ux = dxE / distE;
          const uy = dyE / distE;
          const tipOffset = b.r + (isHi ? 6.5 : 5);
          const tipX = b.sx - ux * Math.min(tipOffset, distE * 0.45);
          const tipY = b.sy - uy * Math.min(tipOffset, distE * 0.45);

          ctx.beginPath();
          ctx.moveTo(a.sx, a.sy);
          ctx.lineTo(tipX, tipY);
          ctx.globalAlpha = dimmed ? 0.08 : isHi ? 0.92 : 0.36;
          ctx.strokeStyle = grad;
          ctx.lineWidth = dimmed ? 0.55 : isHi ? 2.2 : 0.95;
          ctx.stroke();

          // Subtle open chevron at target vertex indicating dependency direction (source -> target)
          if (distE > 22) {
            const headLen = isHi ? 6.0 : 3.8;
            const headSpread = 0.42;
            const ang = Math.atan2(uy, ux);
            ctx.beginPath();
            ctx.moveTo(
              tipX - headLen * Math.cos(ang - headSpread),
              tipY - headLen * Math.sin(ang - headSpread)
            );
            ctx.lineTo(tipX, tipY);
            ctx.lineTo(
              tipX - headLen * Math.cos(ang + headSpread),
              tipY - headLen * Math.sin(ang + headSpread)
            );
            ctx.strokeStyle = colB;
            ctx.lineWidth = dimmed ? 0.5 : isHi ? 1.35 : 0.75;
            ctx.globalAlpha = dimmed ? 0.05 : isHi ? 0.62 : 0.22;
            ctx.stroke();
          }

          // Light, subtle ambient pulse along active or idle edges (travels source -> target)
          if (isHi || !focusId) {
            const phase = (tick * (isHi ? 0.75 : 0.28) + (srcNode._idx * 0.17)) % 1;
            const bx = a.sx + (tipX - a.sx) * phase;
            const by = a.sy + (tipY - a.sy) * phase;
            ctx.globalAlpha = isHi ? 0.68 : 0.34;
            ctx.beginPath();
            ctx.arc(bx, by, isHi ? 1.65 : 0.92, 0, Math.PI * 2);
            ctx.fillStyle = isHi ? '#f8fafc' : '#e2e8f0';
            ctx.fill();
          }
          ctx.restore();
        } else {
          const { n, p } = item;
          const st = ATOM_STYLES[n.kind] || ATOM_STYLES.core;
          const isTarget = n.id === focusId;
          const isHi = !focusId || hiNodes.has(n.id);
          const r = p.r * (isTarget ? 1.55 : isHi && focusId ? 1.18 : 1);

          ctx.save();
          // Soft vibrant starlight glow around each tiny dot
          if (isHi) {
            const auraR = r * (isTarget ? 5.2 : 3.8);
            const aura = ctx.createRadialGradient(p.sx, p.sy, 0, p.sx, p.sy, auraR);
            aura.addColorStop(0, isTarget ? 'rgba(255,255,255,0.85)' : st.glow);
            aura.addColorStop(0.4, isTarget ? st.glow : st.glow.replace(/0\.\d+\)/, '0.20)'));
            aura.addColorStop(1, 'transparent');
            ctx.beginPath();
            ctx.arc(p.sx, p.sy, auraR, 0, Math.PI * 2);
            ctx.fillStyle = aura;
            ctx.fill();
          }

          // Tiny bright star-dot core
          ctx.beginPath();
          ctx.arc(p.sx, p.sy, r, 0, Math.PI * 2);
          ctx.fillStyle = !isHi ? 'rgba(148, 163, 184, 0.22)' : isTarget ? '#ffffff' : st.mid;
          ctx.fill();

          if (isHi && !isTarget) {
            // Pinpoint white star center
            ctx.beginPath();
            ctx.arc(p.sx, p.sy, r * 0.45, 0, Math.PI * 2);
            ctx.fillStyle = st.hi;
            ctx.fill();
          }

          // Subtle highlight halo ring on hovered vertex or relied-on external vertex
          if (isTarget || (focusId && isHi && (n.kind === 'external' || n.kind === 'core'))) {
            ctx.beginPath();
            ctx.arc(p.sx, p.sy, r + 3.5, 0, Math.PI * 2);
            ctx.strokeStyle = isTarget ? 'rgba(255, 255, 255, 0.85)' : 'rgba(200, 90, 106, 0.62)';
            ctx.lineWidth = isTarget ? 1.4 : 1.1;
            ctx.stroke();
          }

          // Collect hover labels for collision-free placement pass (never draw overlapping text)
          if (focusId && isHi) {
            const isExt = n.kind === 'external' || n.kind === 'core';
            const text = n.title.replace(/^External:\s*/, '');
            pendingLabels.push({ n, p, r, isTarget, isExt, text });
          }
          ctx.restore();
        }
      }

      // Collision-free 2D hover label pass (prioritizes hovered vertex first, then front-to-back)
      if (pendingLabels.length) {
        pendingLabels.sort((a, b) => (b.isTarget ? 1 : 0) - (a.isTarget ? 1 : 0) || a.p.z - b.p.z);
        const placedBoxes = [];
        const overlapsAny = (x, y, bw, bh) => placedBoxes.some(b =>
          x < b.x + b.w + 4 && x + bw + 4 > b.x && y < b.y + b.h + 3 && y + bh + 3 > b.y
        );

        for (const lbl of pendingLabels) {
          const { p, r, isTarget, isExt, text } = lbl;
          ctx.save();
          ctx.font = `${isTarget ? '600 12.5px' : '400 11px'} Inter, sans-serif`;
          const tw = ctx.measureText(text).width;
          const bw = tw + 10;
          const bh = 18;

          const candidates = [
            [p.sx + r + 8, p.sy - 8],
            [p.sx - r - 8 - bw, p.sy - 8],
            [p.sx - bw / 2, p.sy - r - bh - 5],
            [p.sx - bw / 2, p.sy + r + 6],
            [p.sx + r + 8, p.sy - 28],
            [p.sx + r + 8, p.sy + 14],
            [p.sx - r - 8 - bw, p.sy - 28],
            [p.sx - r - 8 - bw, p.sy + 14]
          ];

          let chosen = null;
          for (const [cx, cy] of candidates) {
            const x = Math.max(6, Math.min(w - bw - 6, cx));
            const y = Math.max(6, Math.min(h - bh - 6, cy));
            if (!overlapsAny(x, y, bw, bh)) {
              chosen = { x, y };
              break;
            }
          }
          // Skip secondary labels if crowded instead of ever drawing overlapping text
          if (!chosen && !isTarget) {
            ctx.restore();
            continue;
          }
          if (!chosen) {
            chosen = {
              x: Math.max(6, Math.min(w - bw - 6, p.sx + r + 8)),
              y: Math.max(6, Math.min(h - bh - 6, p.sy - 8))
            };
          }
          placedBoxes.push({ x: chosen.x, y: chosen.y, w: bw, h: bh });

          ctx.fillStyle = isTarget ? 'rgba(7, 11, 20, 0.80)' : 'rgba(7, 11, 20, 0.56)';
          ctx.beginPath();
          ctx.roundRect(chosen.x, chosen.y, bw, bh, 5);
          ctx.fill();
          ctx.fillStyle = isTarget
            ? 'rgba(255, 255, 255, 0.96)'
            : isExt
              ? 'rgba(242, 198, 204, 0.86)'
              : 'rgba(226, 232, 240, 0.78)';
          ctx.fillText(text, chosen.x + 5, chosen.y + 12.5);
          ctx.restore();
        }
      }

      requestAnimationFrame(draw);
    }

    draw();

    return {
      ATOM_STYLES,
      getNodes: () => model.nodes,
      getLinks: () => model.links,
      setDomain(nextDomain) {
        currentDomain = nextDomain;
        hoveredId = null;
        lockedId = null;
        model = buildSubgraph(rawGraph, nextDomain);
        indexModel();
        rotY = model.bestRotY;
        rotX = model.defaultRotX;
        zoom = 1.0;
        computeHighlights();
      },
      hoverNode(id) {
        hoveredId = id;
        if (id && byId.has(id)) {
          autoSpin = false;
          rotateToward(byId.get(id));
        }
        computeHighlights();
      },
      lockNode(id) {
        lockedId = lockedId === id ? null : id;
        if (lockedId && byId.has(lockedId)) {
          autoSpin = false;
          rotateToward(byId.get(lockedId));
        }
        computeHighlights();
      },
      toggleSpin() {
        autoSpin = !autoSpin;
        return autoSpin;
      },
      reset() {
        hoveredId = null;
        lockedId = null;
        rotY = model.bestRotY;
        rotX = model.defaultRotX;
        zoom = 1.0;
        autoSpin = !reducedMotion;
        computeHighlights();
      },
      destroy() { alive = false; }
    };
  }

  window.AnicutMolecule = { create: createMoleculeViewer, ATOM_STYLES };
})();
