#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_root/paper"

if command -v tectonic >/dev/null 2>&1; then
  tectonic --keep-logs --keep-intermediates main.tex
elif command -v latexmk >/dev/null 2>&1; then
  latexmk -pdf -file-line-error -halt-on-error -interaction=nonstopmode main.tex
else
  echo "Install Tectonic or TeX Live with latexmk to build the paper." >&2
  exit 1
fi

cp main.pdf mraf_caterpillars.pdf
echo "Built paper/mraf_caterpillars.pdf"
