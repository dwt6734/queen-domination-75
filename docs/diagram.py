#!/usr/bin/env python3
"""Render the 75 by 75 upper-bound diagram using Python's standard library.

Run from the repository root with python3 docs/diagram.py. Pass a path to
Witness.lean as the first argument when using a separate source tree.
"""
from ast import literal_eval
from html import escape
from pathlib import Path
import re
import sys

source = Path(sys.argv[1] if len(sys.argv) > 1 else "lean/Queen75/Witness.lean")
witness = source.read_text(encoding="utf-8")
near = literal_eval(witness.split("def near : List Cell :=")[1].split("def witness")[0].strip())
added = literal_eval(re.search(r"def witness := (\(.*?\)) :: near", witness)[1])


def missed(queens):
    return [(x, y) for x in range(75) for y in range(75)
            if not any(x == a or y == b or abs(x - a) == abs(y - b) for a, b in queens)]


holes = missed(near)
full = near + [added]
if (len(set(full)) != 39 or len(full) != 39 or added != (37, 0)
        or any(not (0 <= x < 75 and 0 <= y < 75) for x, y in full)
        or holes != [(16, 0), (58, 0)] or missed(full)):
    raise ValueError("The placement does not match the diagram.")

navy, red, teal = "#122e47", "#bc3819", "#007962"
muted, line, shade, pale = "#41556a", "#bdd1d8", "#ccdde4", "#eef4f6"
svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1024 500" width="1024" height="500" '
       'role="img" aria-labelledby="title description">',
       '<title id="title">A cover of a 75 × 75 board with 39 queens</title>',
       '<desc id="description">The 38 dark dots show the placement of Östergård and Weakley (2001). '
       'The rings mark the only two missed squares, (16, 0) and (58, 0). '
       'Adding the queen at (37, 0), marked with a diamond, covers both.</desc>']
put = svg.append


def caption(x, y, label, size=20, color=muted, bold=False, center=False, serif=False):
    font = "Georgia, Liberation Serif, serif" if serif else "Arial, Liberation Sans, sans-serif"
    put(f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" font-family="{font}" '
        f'font-weight="{700 if bold else 400}" text-anchor="{"middle" if center else "start"}">'
        f'{escape(label)}</text>')


def mark(kind, x, y, r):
    if kind == "queen":
        put(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{navy}" stroke="white" stroke-width="1.2"/>')
    elif kind == "hole":
        put(f'<circle cx="{x}" cy="{y}" r="{r}" fill="white" stroke="{red}" stroke-width="3"/>')
    elif kind == "extra":
        put(f'<path d="M{x} {y-r}l{r} {r} -{r} {r} -{r} -{r}Z" fill="{teal}" '
            'stroke="white" stroke-width="1.3"/>')


# Coordinates are zero-based, with the origin at the bottom left.
put('<rect width="1024" height="500" rx="12" fill="white"/>')
put('<defs><pattern id="board" patternUnits="userSpaceOnUse" x="25" y="25" width="12" height="12">')
put(f'<rect width="12" height="12" fill="{pale}"/>')
put(f'<path d="M0 0h6v6H0zM6 6h6v6H6z" fill="{shade}"/></pattern></defs>')
put(f'<rect x="25" y="25" width="450" height="450" fill="url(#board)" stroke="{line}"/>')
put(f'<rect x="25" y="469" width="450" height="6" fill="#94d5c6"/>')
put('<g id="placement">')
for a, b in near:
    mark("queen", 28 + 6*a, 472 - 6*b, 5)
for a, b in holes:
    mark("hole", 28 + 6*a, 472 - 6*b, 6)
mark("extra", 28 + 6*added[0], 472 - 6*added[1], 9)
put('</g>')

caption(518, 65, "A cover with 39 queens", 39, navy, True, serif=True)
caption(519, 101, "75 × 75 board, with coordinates starting at 0", 20)
put(f'<path d="M519 125H984" stroke="{line}"/>')
for i, (kind, heading, detail, color, size) in enumerate([
    ("queen", "38 original queens", "Placement by Östergård & Weakley (2001)", navy, 8),
    ("hole", "Two uncovered squares", "Both lie in the bottom row.", red, 7),
    ("extra", "One additional queen", "It covers both squares along that row.", teal, 11),
]):
    y = 163 + 77*i
    mark(kind, 531, y-7, size)
    caption(555, y, heading, 22, color, True)
    caption(555, y+27, detail, 19)

# A second view of row zero, using the same horizontal scale as the board.
put(f'<rect x="510" y="370" width="483" height="105" rx="8" fill="{pale}"/>')
put(f'<path d="M526 410H976" stroke="{teal}" stroke-width="2"/>')
for a, b in [holes[0], added, holes[1]]:
    x = 529 + 6*a
    mid = (a, b) == added
    mark("extra" if mid else "hole", x, 410, 13 if mid else 8)
    caption(x, 451, str((a, b)), 20, teal if mid else red, True, center=True)
put('</svg>')
Path(__file__).with_name("cover.svg").write_text("\n".join(svg) + "\n", encoding="utf-8")
