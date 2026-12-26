#!/usr/bin/env python3
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
"""Draws the banner, the way of a proof and the times of the README, each for a light and for a dark page.

  python3 scripts/draw-readme.py

The times are those of docs/arena.md. Change them here when they change there.
"""
import html
from pathlib import Path

OUT = Path(__file__).resolve().parent.parent / "docs/images"
SANS = "-apple-system,BlinkMacSystemFont,'Segoe UI','Noto Sans',Helvetica,Arial,sans-serif"
MONO = "ui-monospace,SFMono-Regular,Menlo,Consolas,'DejaVu Sans Mono',monospace"
THEMES = {
    "light": dict(ink="#1f2328", soft="#59636e", line="#d1d9e0", card="#f6f8fa", accent="#5b3fd6", good="#1a7f37", bar="#afb8c1",
                  from_="#6d4aff", to="#b14bd8"),
    "dark": dict(ink="#f0f6fc", soft="#9198a1", line="#3d444d", card="#151b23", accent="#a792ff", good="#3fb950", bar="#59636e",
                 from_="#8a6dff", to="#d07bf0"),
}
SECONDS = [  # Mathlib on Lean 4.38.0-rc1
    ("Lean's kernel", "one thread", 649.23, "649 s"),
    ("Diesis", "processor time of its eight threads", 66.99, "67 s"),
    ("Diesis", "on the clock", 15.81, "16 s"),
]


def text(x, y, words, size, colour, weight=400, anchor="start", font=SANS, more=""):
    return (f'<text x="{x}" y="{y}" font-family="{font}" font-size="{size}" font-weight="{weight}" fill="{colour}" '
            f'text-anchor="{anchor}"{more}>{html.escape(words, quote=False)}</text>')


def picture(width, height, label, body):
    return "\n".join([f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" height="{height}" '
                      f'role="img" aria-label="{html.escape(label)}">', *body, "</svg>", ""])


def banner(c):
    # The sharp sign, which is what a diesis is, with a check mark for its last stroke.
    sign = [
        f'<defs><linearGradient id="g" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="{c["from_"]}"/>'
        f'<stop offset="1" stop-color="{c["to"]}"/></linearGradient></defs>',
        '<rect x="112" y="22" width="112" height="112" rx="26" fill="url(#g)"/>',
        '<g fill="none" stroke="#fff" stroke-linecap="round" stroke-linejoin="round">',
        '<path stroke-width="7" d="M155 48V112M181 42V106"/>',
        '<path stroke-width="11" d="M142 72L194 60"/>',
        '<path stroke-width="11" d="M142 92L157 105L196 80"/>',
        "</g>",
    ]
    return picture(816, 156, "Diesis. Prove your C# code right for every input.", [
        *sign,
        text(252, 76, "Diesis", 58, c["ink"], 700, more=' letter-spacing="-1.5"'),
        text(442, 76, "QED, PDQ.", 22, c["soft"], more=' font-style="italic"'),
        text(254, 119, "Prove your C# code right for every input.", 25, c["ink"], 600),
    ])


def way(c):
    steps = [("Your compiled C#", "a method and a claim"), ("Lean", "a model and a proof"),
             ("Two kernels", "check every step"), ("dotnet test", "same code as proved?")]
    wide, gap, out = 178, 34, []
    for i, (title, below) in enumerate(steps):
        x = 1 + i * (wide + gap - 2)
        out.append(f'<rect x="{x}" y="1" width="{wide}" height="76" rx="12" fill="{c["card"]}" stroke="{c["line"]}"/>')
        out.append(text(x + wide / 2, 34, title, 16, c["ink"], 600, "middle"))
        out.append(text(x + wide / 2, 57, below, 13, c["soft"], 400, "middle"))
        if i:
            out.append(f'<path d="M{x - 26} 39h18m-6 -6l6 6l-6 6" fill="none" stroke="{c["accent"]}" stroke-width="2.5" '
                       'stroke-linecap="round" stroke-linejoin="round"/>')
    return picture(816, 78, "From your compiled C# to a model and a proof in Lean, checked by two kernels, and compared by dotnet test "
                            "with the code it has loaded.", out)


def times(c):
    left, widest, y, out = 300, 440, 22, [text(0, 18, "Checking all of Mathlib", 16, c["ink"], 600)]
    for who, what, seconds, says in SECONDS:
        y += 34
        ours = who == "Diesis"
        length = round(widest * seconds / SECONDS[0][2], 1)
        out.append(f'<text x="0" y="{y}" font-family="{SANS}" font-size="14" fill="{c["soft"]}"><tspan fill="{c["ink"]}" '
                   f'font-weight="600">{html.escape(who, quote=False)}</tspan>, {what}</text>')
        out.append(f'<path d="M{left} {y - 14}h{length - 4:.1f}a4 4 0 0 1 4 4v10a4 4 0 0 1 -4 4h-{length - 4:.1f}z" '
                   f'fill="{c["accent"] if ours else c["bar"]}"/>')
        out.append(text(left + length + 10, y, says, 14, c["ink"], 600))
    return picture(816, y + 14, "Seconds to check all of Mathlib. Lean's kernel with one thread: 649. Diesis: 67 of processor time over "
                                "eight threads, and 16 on the clock.", out)


def main():
    OUT.mkdir(exist_ok=True)
    for theme, colours in THEMES.items():
        for name, draw in (("banner", banner), ("how-it-works", way), ("mathlib", times)):
            (OUT / f"{name}-{theme}.svg").write_text(draw(colours), encoding="utf-8")


if __name__ == "__main__":
    main()
