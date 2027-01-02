#!/bin/bash
# Build a paper's PDF and Word file from its Markdown source.
# Usage: tools/build_paper.sh paper2/paper2_final.md
# Needs pandoc (3.x), XeLaTeX (TeX Live), and the FreeSerif and Latin Modern Math fonts.
# Pandoc's superscript/subscript extensions are switched off because the text writes
# inline formulas such as e^{-θL} in plain characters.
set -euo pipefail
src="$1"; out="${src%.md}"; here="$(cd "$(dirname "$0")" && pwd)"
fmt=markdown-superscript-subscript+autolink_bare_uris
title="$(head -n1 "$src" | sed 's/^# //')"
pandoc -f "$fmt" "$src" -o "$out.pdf" --pdf-engine=xelatex \
  -V mainfont="FreeSerif" -V monofont="DejaVu Sans Mono" -V mathfont="Latin Modern Math" \
  -V geometry:margin=2.5cm -V fontsize=11pt -V colorlinks -V linkcolor=blue -V urlcolor=blue \
  -H "$here/pdf_header.tex" -V title-meta="$title" -V author-meta='Alan Okpechi Calder\'"'"'{o}n'
pandoc -f "$fmt" "$src" -o "$out.docx"
