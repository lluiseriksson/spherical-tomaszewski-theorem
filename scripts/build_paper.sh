#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../paper"
pdflatex -interaction=nonstopmode -halt-on-error main.tex
bibtex main
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
echo "=== LOG AUDIT ==="
grep -E "Overfull|Underfull|Warning|Error" main.log || echo "ZERO WARNINGS / ZERO OVERFULLS"
