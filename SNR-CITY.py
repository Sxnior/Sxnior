#!/usr/bin/env python3
"""
SNR CITY
Redraws the pixel city on this profile once a day from the public activity graph.
Every tower is a day with work on it. It only ever sees how much was done each day, never what on.
"""
import json
import math
import os
import random
import re
import urllib.request

import numpy as np

BRASS = "#c19a57"

COLOURS = dict(
    # the figure
    ink="#060507", fab="#1d1b20", fabHi="#34313a", fabRim="#6d6974", trouser="#28262d",
    skin="#a35c36", skinD="#6d3a20", eyeW="#f3efe6", eyeD="#1c0c07", shoe="#e9e6e0", metal="#8b8792", metalD="#4d4a54",
    # night sky, moon and clouds
    sky0="#09080b", sky1="#0e0d11", sky2="#151418", sky3="#1d1b21", sky4="#27252c", sky5="#33303a",
    halo="#2b2930", star="#f4f1ea", starD="#77737f", moon="#ece8df", moonS="#cfcac0", moonD="#b0aaa1",
    cloudL="#5b5764", cloudM="#403d48", cloudD="#2f2c35",
    # the city, from far away to close up
    far="#1f1d23", farW="#3b3841", mid="#161519", midW="#5c5242", near="#0b0a0d", nearL="#26242a", brick="#141317",
    win=BRASS, winP="#f1e6d3", lamp=BRASS, lampP="#f1e6d3", winD="#393122", glow="#e5cb9e",
    # lettering, frames and panels
    title="#ffffff", titleB="#cbc7cf", titleX="#4a4751", titleO="#050406", text="#f3f0ea", textD="#a8a3af",
    accent=BRASS, accentD="#7a6137", onAccent="#120d05", frame="#4b4853", panel="#121114", panelL="#1f1d23", line="#3a3742",
    c1=BRASS, c2="#8e8996", c3="#d8d4dd",
    # GitHub's own dark page colour: a tile in it is invisible there, and keeps the small icons readable on a white page
    page="#0d1117",
)

SLOTS = [None] + sorted(COLOURS)

IDX = {name: i for i, name in enumerate(SLOTS)}


class Layer:
    """One sheet of the picture. A sheet can move or blink on its own (cls names the animation)."""

    def __init__(self, w, h, cls=None, ox=0, oy=0):
        self.a = np.zeros((h, w), dtype=np.uint8)
        self.w, self.h, self.cls, self.ox, self.oy = w, h, cls, ox, oy

    def px(self, x, y, c):
        if 0 <= x < self.w and 0 <= y < self.h:
            self.a[y, x] = IDX[c] if c else 0

    def rect(self, x, y, w, h, c):
        x0, y0, x1, y1 = max(0, x), max(0, y), min(self.w, x + w), min(self.h, y + h)
        if x1 > x0 and y1 > y0:
            self.a[y0:y1, x0:x1] = IDX[c] if c else 0

    def box(self, x, y, w, h, line, fill=None, cut=1):
        """A framed box with stepped (pixel-round) corners. The corners show whatever was there before."""
        before = self.a.copy() if cut else None
        if fill:
            self.rect(x, y, w, h, fill)
        self.rect(x, y, w, 1, line), self.rect(x, y + h - 1, w, 1, line)
        self.rect(x, y, 1, h, line), self.rect(x + w - 1, y, 1, h, line)
        for i in range(cut):
            for j in range(cut - i):
                for cx, cy in ((x + i, y + j), (x + w - 1 - i, y + j), (x + i, y + h - 1 - j), (x + w - 1 - i, y + h - 1 - j)):
                    if 0 <= cy < self.a.shape[0] and 0 <= cx < self.a.shape[1]:
                        self.a[cy, cx] = before[cy, cx]
            for cx, cy in ((x + i, y + cut - i), (x + w - 1 - i, y + cut - i), (x + i, y + h - 1 - cut + i), (x + w - 1 - i, y + h - 1 - cut + i)):
                self.px(cx, cy, line)
        if cut:
            for cx, cy in ((x + cut, y), (x + w - 1 - cut, y), (x + cut, y + h - 1), (x + w - 1 - cut, y + h - 1)):
                self.px(cx, cy, line)

    def disc(self, cx, cy, r, c, clip=None):
        for y in range(int(cy - r) - 1, int(cy + r) + 2):
            for x in range(int(cx - r) - 1, int(cx + r) + 2):
                if (x - cx) ** 2 + (y - cy) ** 2 <= r * r + r * 0.35 and (clip is None or clip(x, y)):
                    self.px(x, y, c)

    def line(self, x0, y0, x1, y1, c, t=1):
        n = max(abs(x1 - x0), abs(y1 - y0), 1)
        for i in range(n + 1):
            self.rect(round(x0 + (x1 - x0) * i / n), round(y0 + (y1 - y0) * i / n), t, t, c)

    def poly(self, pts, c):
        ys = [p[1] for p in pts]
        for y in range(math.floor(min(ys)), math.ceil(max(ys)) + 1):
            xs = []
            for (xa, ya), (xb, yb) in zip(pts, pts[1:] + pts[:1]):
                if (ya <= y < yb) or (yb <= y < ya):
                    xs.append(xa + (y - ya) * (xb - xa) / (yb - ya))
            xs.sort()
            for a, b in zip(xs[::2], xs[1::2]):
                self.rect(round(a), y, max(1, round(b) - round(a)), 1, c)

    def sprite(self, x, y, rows, key, flip=False):
        for j, row in enumerate(rows):
            row = row[::-1] if flip else row
            for i, ch in enumerate(row):
                if ch in key and key[ch]:
                    self.px(x + i, y + j, key[ch])

    def stamp(self, x, y, mask, c):
        h, w = mask.shape
        for j in range(h):
            for i in range(w):
                if mask[j, i]:
                    self.px(x + i, y + j, c)


def runs_to_path(mask, ox=0, oy=0):
    """Join squares of one colour into as few rectangles as possible."""
    h, w = mask.shape
    live, out = {}, []
    for y in range(h + 1):
        now = {}
        if y < h and mask[y].any():
            row = np.concatenate(([0], mask[y].astype(np.int8), [0]))
            d = np.diff(row)
            for a, b in zip(np.where(d == 1)[0], np.where(d == -1)[0]):
                now[(int(a), int(b))] = live.pop((int(a), int(b)), y)
        for (a, b), y0 in live.items():
            out.append((y0, a, b - a, y - y0))
        live = now
    out.sort()
    d, px, py = [], 0, 0
    for y0, a, ww, hh in out:
        x, y = a + ox, y0 + oy
        d.append(f"m{x - px} {y - py}h{ww}v{hh}h-{ww}z")
        px, py = x, y
    return "".join(d)

MOTION = {
    "tw1": ".tw1{animation:tw 5s steps(1) infinite}@keyframes tw{0%,62%{opacity:1}63%,78%{opacity:.25}79%,100%{opacity:1}}",
    "tw2": ".tw2{animation:tww 7s steps(1) infinite}@keyframes tww{0%,20%{opacity:.3}21%,80%{opacity:1}81%,100%{opacity:.3}}",
    "w1": ".w1{animation:wa 11s steps(1) infinite}@keyframes wa{0%,55%{opacity:1}56%,88%{opacity:0}89%,100%{opacity:1}}",
    "w2": ".w2{animation:wb 17s steps(1) infinite}@keyframes wb{0%,30%{opacity:0}31%,90%{opacity:1}91%,100%{opacity:0}}",
    "sign": ".sign{animation:sg 9s steps(1) infinite}@keyframes sg{0%,70%{opacity:1}71%{opacity:.35}72%{opacity:1}74%{opacity:.35}75%,100%{opacity:1}}",
    "cur": ".cur{animation:cu 1.2s steps(1) infinite}@keyframes cu{0%,55%{opacity:1}56%,100%{opacity:0}}",
    "blink": ".blink{opacity:0;animation:bl 6s steps(1) infinite}@keyframes bl{0%,94%{opacity:0}95%,98%{opacity:1}99%,100%{opacity:0}}",
    "beacon": ".beacon{animation:bc 2.4s steps(1) infinite}@keyframes bc{0%,60%{opacity:1}61%,100%{opacity:.15}}",
    "dr1": ".dr1{animation:da 48s steps(16) infinite alternate}@keyframes da{to{transform:translateX(16px)}}",
    "dr2": ".dr2{animation:db 80s steps(20) infinite alternate}@keyframes db{to{transform:translateX(-20px)}}",
    "bob": ".bob{animation:bo 3.2s steps(1) infinite}@keyframes bo{0%,49%{transform:translateY(0)}50%,100%{transform:translateY(-1px)}}",
    "bob2": ".bob2{animation:bp 4.4s steps(1) infinite}@keyframes bp{0%,49%{transform:translateY(-1px)}50%,100%{transform:translateY(0)}}",
}

PROPER = ["SNR", "GitHub"]


def proper(text):
    """Give names their usual capitals, since people using a screen reader hear this text."""
    for name in PROPER:
        text = re.sub(rf"\b{re.escape(name)}\b", name, text, flags=re.I)
    return text


class Picture:
    def __init__(self, w, h, scale, alt, notch=3, below=0):
        """below: empty rows left under the picture, so words that follow it have room."""
        self.w, self.h, self.scale, self.alt, self.notch, self.below = w, h, scale, proper(alt), notch, below
        self.layers = []

    def layer(self, cls=None, w=None, h=None, ox=0, oy=0):
        L = Layer(w or self.w, h or self.h, cls, ox, oy)
        self.layers.append(L)
        return L

    def corner_clip(self):
        n, w, h = self.notch, self.w, self.h
        if not n:
            return None
        p = [f"M{n} 0H{w - n}"]
        p += [f"v1h1" for _ in range(n)]
        p += [f"V{h - n}"] + [f"h-1v1" for _ in range(n)] + [f"H{n}"] + [f"v-1h-1" for _ in range(n)] + [f"V{n}"] + [f"h1v-1" for _ in range(n)]
        return "".join(p) + "z"

    def svg(self):
        used, body = set(), []
        for L in self.layers:
            parts = []
            for i in np.unique(L.a):
                if i:
                    used.add(int(i))
                    parts.append(f'<path class="k{i}" d="{runs_to_path(L.a == i, L.ox, L.oy)}"/>')
            if parts:
                body.append(f'<g class="{L.cls}">' + "".join(parts) + "</g>" if L.cls else "".join(parts))
        css = "".join(f".k{i}{{fill:{COLOURS[SLOTS[i]]}}}" for i in sorted(used))
        moves = [MOTION[c] for c in dict.fromkeys(L.cls for L in self.layers if L.cls)]
        if moves:
            css += "@media (prefers-reduced-motion:no-preference){" + "".join(moves) + "}"
            if any(L.cls == "blink" for L in self.layers):
                css = ".blink{opacity:0}" + css
        clip = self.corner_clip()
        inner = "".join(body)
        if clip:
            inner = f'<clipPath id="f"><path d="{clip}"/></clipPath><g clip-path="url(#f)">{inner}</g>'
        alt = self.alt.replace("&", "&amp;").replace("<", "&lt;")
        return (
            f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {self.w} {self.h + self.below}" width="{self.w * self.scale}" '
            f'height="{(self.h + self.below) * self.scale}" shape-rendering="crispEdges" role="img"><title>{alt}</title><style>{css}</style>{inner}</svg>'
        )

    def flat(self):
        """The finished picture as plain colour values, for checking by eye."""
        img = np.zeros((self.h, self.w, 4), dtype=np.uint8)
        for L in self.layers:
            if L.cls == "blink":
                continue
            for i in np.unique(L.a):
                if not i:
                    continue
                r, g, b = (int(COLOURS[SLOTS[i]][k:k + 2], 16) for k in (1, 3, 5))
                ys, xs = np.where(L.a == i)
                ys, xs = ys + L.oy, xs + L.ox
                ok = (ys >= 0) & (ys < self.h) & (xs >= 0) & (xs < self.w)
                img[ys[ok], xs[ok]] = (r, g, b, 255)
        n = self.notch
        for i in range(n):
            for j in range(n - i):
                for y, x in ((j, i), (j, self.w - 1 - i), (self.h - 1 - j, i), (self.h - 1 - j, self.w - 1 - i)):
                    img[y, x] = 0
        return img

GLYPHS = {
    "A": ".###./#...#/#...#/#####/#...#/#...#/#...#", "B": "####./#...#/#...#/####./#...#/#...#/####.",
    "C": ".###./#...#/#..../#..../#..../#...#/.###.", "D": "####./#...#/#...#/#...#/#...#/#...#/####.",
    "E": "####/#.../#.../###./#.../#.../####", "F": "####/#.../#.../###./#.../#.../#...",
    "G": ".###./#...#/#..../#.###/#...#/#...#/.###.", "H": "#...#/#...#/#...#/#####/#...#/#...#/#...#",
    "I": "###/.#./.#./.#./.#./.#./###", "J": "...#/...#/...#/...#/...#/#..#/.##.",
    "K": "#...#/#..#./#.#../##.../#.#../#..#./#...#", "L": "#.../#.../#.../#.../#.../#.../####",
    "M": "#...#/##.##/#.#.#/#.#.#/#...#/#...#/#...#", "N": "#...#/##..#/#.#.#/#.#.#/#..##/#...#/#...#",
    "O": ".###./#...#/#...#/#...#/#...#/#...#/.###.", "P": "####./#...#/#...#/####./#..../#..../#....",
    "Q": ".###./#...#/#...#/#...#/#.#.#/#..#./.##.#", "R": "####./#...#/#...#/####./#.#../#..#./#...#",
    "S": ".####/#..../#..../.###./....#/....#/####.", "T": "#####/..#../..#../..#../..#../..#../..#..",
    "U": "#...#/#...#/#...#/#...#/#...#/#...#/.###.", "V": "#...#/#...#/#...#/#...#/#...#/.#.#./..#..",
    "W": "#...#/#...#/#...#/#.#.#/#.#.#/##.##/#...#", "X": "#...#/#...#/.#.#./..#../.#.#./#...#/#...#",
    "Y": "#...#/#...#/.#.#./..#../..#../..#../..#..", "Z": "#####/....#/...#./..#../.#.../#..../#####",
    "0": ".##./#..#/#..#/#..#/#..#/#..#/.##.", "1": ".#./##./.#./.#./.#./.#./###",
    "2": ".###./#...#/....#/..##./.#.../#..../#####", "3": "####./....#/....#/.###./....#/....#/####.",
    "4": "...#./..##./.#.#./#..#./#####/...#./...#.", "5": "#####/#..../####./....#/....#/#...#/.###.",
    "6": ".###./#..../#..../####./#...#/#...#/.###.", "7": "#####/....#/...#./..#../..#../..#../..#..",
    "8": ".###./#...#/#...#/.###./#...#/#...#/.###.", "9": ".###./#...#/#...#/.####/....#/....#/.###.",
    "a": "...../...../.###./....#/.####/#...#/.####", "b": "#..../#..../####./#...#/#...#/#...#/####.",
    "c": "..../..../.###/#.../#.../#.../.###", "d": "....#/....#/.####/#...#/#...#/#...#/.####",
    "e": "...../...../.###./#...#/#####/#..../.###.", "f": "..##/.#../####/.#../.#../.#../.#..",
    "g": "...../...../.####/#...#/#...#/#...#/.####/....#/.###.", "h": "#..../#..../####./#...#/#...#/#...#/#...#",
    "i": "#/./#/#/#/#/#", "j": ".#/../.#/.#/.#/.#/.#/.#/#.", "k": "#.../#.../#..#/#.#./##../#.#./#..#",
    "l": "#/#/#/#/#/#/#", "m": "...../...../####./#.#.#/#.#.#/#.#.#/#.#.#", "n": "...../...../####./#...#/#...#/#...#/#...#",
    "o": "...../...../.###./#...#/#...#/#...#/.###.", "p": "...../...../####./#...#/#...#/#...#/####./#..../#....",
    "q": "...../...../.####/#...#/#...#/#...#/.####/....#/....#", "r": "..../..../#.##/##../#.../#.../#...",
    "s": "..../..../.###/#.../.##./...#/###.", "t": ".#./.#./###/.#./.#./.#./.##", "u": "...../...../#...#/#...#/#...#/#...#/.####",
    "v": "...../...../#...#/#...#/#...#/.#.#./..#..", "w": "...../...../#...#/#.#.#/#.#.#/#.#.#/.#.#.",
    "x": "...../...../#...#/.#.#./..#../.#.#./#...#", "y": "...../...../#...#/#...#/#...#/#...#/.####/....#/.###.",
    "z": "..../..../####/...#/.##./#.../####",
    ".": "./././././././#"[:13], ",": "../../../../../.#/.#/#.", ":": "././#/././#/.", "'": "#/#/./././././",
    "-": "..../..../..../####/..../..../....", "+": "...../..#../..#../#####/..#../..#../.....",
    "/": "....#/....#/...#./..#../.#.../#..../#....", "&": ".##../#..#./#.#../.#.../#.#.#/#..#./.##.#",
    "!": "#/#/#/#/#/./#", "?": ".###./#...#/....#/..##./..#../...../..#..", "(": ".#/#./#./#./#./#./.#", ")": "#./.#/.#/.#/.#/.#/#.",
    ">": "#.../.#../..#./...#/..#./.#../#...", "<": "...#/..#./.#../#.../.#../..#./...#", "·": "../../../##/##/../..",
    "→": "...../..#../...#./#####/...#./..#../.....", "↗": "...../.####/...##/..#.#/.#..#/#..../.....", "%": "##..#/##..#/...#./..#../.#.../#..##/#..##",
}


def glyph(ch):
    if ch == ".":
        return np.array([[0], [0], [0], [0], [0], [0], [1]], dtype=bool)
    rows = [r for r in GLYPHS[ch].split("/")]
    w = max(len(r) for r in rows)
    return np.array([[c == "#" for c in r.ljust(w, ".")] for r in rows], dtype=bool)


def smooth2(m):
    """Double a letter's size and round its steps off, so big and small letters share one square size."""
    h, w = m.shape
    p = np.pad(m, 1)
    out = np.zeros((h * 2, w * 2), dtype=bool)
    for y in range(h):
        for x in range(w):
            P, A, B, C, D = p[y + 1, x + 1], p[y, x + 1], p[y + 1, x + 2], p[y + 1, x], p[y + 2, x + 1]
            out[2 * y, 2 * x] = A if (C == A and C != D and A != B) else P
            out[2 * y, 2 * x + 1] = B if (A == B and A != C and B != D) else P
            out[2 * y + 1, 2 * x] = C if (D == C and D != B and C != A) else P
            out[2 * y + 1, 2 * x + 1] = D if (B == D and B != A and D != C) else P
    return out


def words(s, big=False, gap=None):
    """A line of lettering as a mask."""
    gap = gap if gap is not None else (2 if big else 1)
    cells, w = [], 0
    for ch in s:
        if ch == " ":
            w += 7 if big else 3
            continue
        g = smooth2(glyph(ch)) if big else glyph(ch)
        cells.append((w, g))
        w += g.shape[1] + gap
    H = 18 if big else 9
    m = np.zeros((H, max(1, w - gap)), dtype=bool)
    for x, g in cells:
        m[: g.shape[0], x: x + g.shape[1]] |= g
    return m


def write(L, x, y, s, c, big=False, gap=None, align="l"):
    m = words(s, big, gap)
    if align == "c":
        x -= m.shape[1] // 2
    if align == "r":
        x -= m.shape[1]
    L.stamp(x, y, m, c)
    return x + m.shape[1]


def sky(L, w, h, horizon):
    """Six flat bands of sky, blended with a dotted edge the way old games did it."""
    L.rect(0, 0, w, h, "sky0")
    stops = [0.14, 0.32, 0.50, 0.67, 0.83]
    for n, s in enumerate(stops):
        y0, c = int(horizon * s), f"sky{n + 1}"
        for x in range(w):
            if x % 4 == 0:
                L.px(x, y0 - 3, c)
            if x % 2 == 0:
                L.px(x, y0 - 2, c)
            if x % 2 == 1:
                L.px(x, y0 - 1, c)
        L.rect(0, y0, w, h - y0, c)
        for x in range(w):
            if x % 4 == 2:
                L.px(x, y0, f"sky{n}")


def stars(P, w, h, seed, n, avoid=()):
    rnd = random.Random(seed)
    sheets = [P.layer(), P.layer("tw1"), P.layer("tw2")]
    placed = 0
    while placed < n:
        x, y = rnd.randrange(4, w - 4), rnd.randrange(4, h)
        if any(ax <= x <= ax + aw and ay <= y <= ay + ah for ax, ay, aw, ah in avoid):
            continue
        L = sheets[placed % 3]
        if placed % 6 == 1:
            L.px(x, y, "star")
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                L.px(x + dx, y + dy, "starD")
        else:
            L.px(x, y, "star" if placed % 2 else "starD")
        placed += 1


def cloud(L, x, y, w, seed, h=8):
    """A long evening cloud: lit along the top, dark along a flat bottom."""
    rnd = random.Random(seed)
    top = []
    lumps = [(rnd.uniform(0.12, 0.88), rnd.uniform(0.10, 0.24), rnd.uniform(0.5, 1.0)) for _ in range(max(3, w // 14))]
    for i in range(w):
        t = i / (w - 1)
        v = 1.0 * math.sin(math.pi * t) * 0.35
        for c, s, a in lumps:
            q = (t - c) / s
            if abs(q) < 1:
                v = max(v, a * math.sqrt(1 - q * q))
        top.append(max(1, round(v * h)))
    for i, t in enumerate(top):
        L.rect(x + i, y + h - t, 1, t, "cloudM")
        L.px(x + i, y + h - t, "cloudL")
        if t > 4 and i % 3:
            L.px(x + i, y + h - t + 1, "cloudL")
        L.px(x + i, y + h - 1, "cloudD")
        if t > 3 and (i + 1) % 2:
            L.px(x + i, y + h - 2, "cloudD")
    L.rect(x - 5, y + h - 1, w + 10, 1, "cloudD")


def lid(hw):
    """First and last row of a block's lid, for each column."""
    hh = (hw + 1) // 2
    half = [2 * k + 1 if hw % 2 else 2 * (k + 1) for k in [j if j < hh else 2 * hh - 1 - j for j in range(2 * hh)]]
    out = {}
    for dx in range(-hw, hw):
        d = -dx - 1 if dx < 0 else dx
        rows = [j for j, w in enumerate(half) if d < w]
        out[dx] = (rows[0], rows[-1])
    return out


def iso(L, cx, cy, hw, h, top, left, right, line="ink"):
    """A block seen from the corner. (cx, cy) is the top point of its lid."""
    edge = lid(hw)
    for dx, (a, b) in edge.items():
        L.px(cx + dx, cy + a - 1, line), L.px(cx + dx, cy + b + h + 1, line)
        L.rect(cx + dx, cy + a, 1, b - a + 1, top)
        L.rect(cx + dx, cy + b + 1, 1, h, left if dx < 0 else right)
    a, b = edge[-hw]
    L.rect(cx - hw - 1, cy + a, 1, b - a + h + 1, line), L.rect(cx + hw, cy + a, 1, b - a + h + 1, line)

CRANE = """
.....a.........
....aKa........
aaaaaaaaaaaaaaa
K...aKa.K.K.K.K
aaaaaaaaaaaaaaa
.w..aKa.....K..
.w..aKa.....K..
....aKa.....K..
....aaa.....K..
....aKa....KKK.
....aKa........
....aKa........
....aaa........
....aKa........
....aKa........
....aKa........
....aaa........
....aKa........
""".strip("\n").split("\n")


def city(weeks, phone=False):
    data = weeks[-10:]
    n, m = len(data), 7
    total, active = sum(map(sum, data)), sum(1 for wk in data for v in wk if v)
    P = Picture(*((171, 181, 2) if phone else (282, 118, 3)), f"SNR City: a pixel city where every tower is a day of work. {total} contributions on {active} days in the last {n} weeks.")
    sky(P.layer(), P.w, P.h, P.h + 32)
    stars(P, P.w, 100 if phone else 62, 77, 26, avoid=[(8, 8, 150, 60)] if phone else [(8, 8, 108, 100)])
    c = P.layer("dr1", w=P.w + 60, ox=-30)
    if phone:
        cloud(c, 40, 84, 36, 21, 7), cloud(c, 162, 90, 32, 25, 6)
    else:
        cloud(c, 176, 28, 40, 21, 7), cloud(c, 268, 40, 34, 25, 6)
    rnd = random.Random(4)
    hw, hh, ox, oy = (8, 4, 74, 83) if phone else (8, 4, 187, 33)
    L = P.layer()
    corners = [(ox, oy - 3), (ox + n * hw + 6, oy + n * hh), (ox + (n - m) * hw, oy + (n + m) * hh + 3), (ox - m * hw - 6, oy + m * hh)]
    for d in range(7, 0, -1):
        L.poly([(x, y + d) for x, y in corners], "ink" if d in (7, 1) else "brick")
    L.poly(corners, "near")
    today = (n - 1, len(data[-1]) - 1)
    for _, i, j in sorted((i + j, i, j) for i in range(n) for j in range(m)):
        x, y = ox + (i - j) * hw, oy + (i + j) * hh
        v = data[i][j] if j < len(data[i]) else 0
        if not v:
            for dx, (a, b) in lid(7).items():
                if abs(dx + 0.5) < 6:
                    L.rect(x + dx, y + a + 1, 1, max(1, b - a - 1), "nearL")
            q = rnd.random()
            if (i, j) == today:
                P.layer().sprite(x - 5, y - 14, CRANE, dict(a="accent", K="accentD", w="metalD"))
                L = P.layer()
            elif q < 0.20:
                L.rect(x, y, 1, 5, "ink"), L.rect(x - 2, y - 4, 5, 4, "ink"), L.rect(x - 1, y - 5, 3, 6, "ink"), L.rect(x - 1, y - 4, 3, 4, "c2"), L.px(x - 1, y - 4, "c3")
            elif q < 0.30:
                L.rect(x, y - 4, 1, 8, "ink"), L.rect(x, y - 5, 2, 1, "win")
            continue
        h = round(5 + 7.4 * math.sqrt(v))
        iso(L, x, y - h, 7, h, "cloudL", "cloudM", "fab")
        lit, edge = 0.38 + min(0.45, v / 26), lid(7)
        for fy in range(3, h - 1, 4):
            for dx in (-6, -4, -2, 1, 3, 5):
                r = rnd.random()
                if r < lit:
                    py = y - h + edge[dx][1] + fy
                    if r < 0.05:
                        L.rect(x + dx, py, 1, 2, "winD"), P.layer("w1" if r < 0.025 else "w2").rect(x + dx, py, 1, 2, "win")
                        L = P.layer()
                    else:
                        L.rect(x + dx, py, 1, 2, "win" if rnd.random() < 0.78 else "winP")
        if v >= 15:
            L.rect(x, y - h - 8, 1, 11, "ink")
            P.layer("beacon").rect(x, y - h - 10, 1, 2, "accent")
            L = P.layer()
    t = P.layer()
    P.layer().box(0, 0, P.w, P.h, "frame", cut=3)
    write(t, 13, 14 if phone else 16, "SNR CITY", "text", big=True)
    if phone:
        for i, line in enumerate(("Every tower is a day I built", "something. The more I did,", "the taller it stands.")):
            write(t, 14, 35 + i * 11, line, "textD")
        write(t, 14, 166, str(total), "accent"), write(t, 14 + words(str(total)).shape[1] + 4, 166, f"contributions in {n} weeks", "text")
        return P
    for i, line in enumerate(("Every tower is a", "day I built something.", "The more I did, the", "taller it stands.")):
        write(t, 14, 38 + i * 11, line, "textD")
    write(t, 14, 90, str(total), "accent"), write(t, 14 + words(str(total)).shape[1] + 4, 90, "contributions", "text")
    write(t, 14, 101, f"in the last {n} weeks", "textD")
    return P


def activity(user):
    ask = "query($user:String!){user(login:$user){contributionsCollection{contributionCalendar{weeks{contributionDays{contributionCount}}}}}}"
    request = urllib.request.Request(
        "https://api.github.com/graphql",
        data=json.dumps({"query": ask, "variables": {"user": user}}).encode(),
        headers={"Authorization": "bearer " + os.environ["GITHUB_TOKEN"], "User-Agent": "SNR-CITY"},
    )
    with urllib.request.urlopen(request, timeout=30) as reply:
        return weeks_from(json.load(reply))


def weeks_from(answer):
    calendar = answer["data"]["user"]["contributionsCollection"]["contributionCalendar"]
    return [[day["contributionCount"] for day in week["contributionDays"]] for week in calendar["weeks"]]


def main():
    weeks = activity(os.environ["GITHUB_REPOSITORY_OWNER"])
    if not any(map(sum, weeks[-10:])):
        print("No activity came back, so the picture stays as it is.")
        return
    for name, phone in (("SNR-CITY", False), ("SNR-CITY-PHONE", True)):
        with open(f"SNR-ART/{name}.svg", "w", encoding="utf-8") as fh:
            fh.write(city(weeks, phone).svg())
    print("Redrawn.")


if __name__ == "__main__":
    main()
