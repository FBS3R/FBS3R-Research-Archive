#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
command -v latexmk >/dev/null || { echo "Install TeX Live (REVTeX 4.2, latexmk, lmodern, xurl, booktabs)." >&2; exit 1; }
mkdir -p build
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir=build manuscript.tex
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir=build supplement.tex
if grep -E 'undefined references|undefined citations|Citation .* undefined|Reference .* undefined|Rerun to get cross-references right' build/*.log; then
  echo "Unresolved references" >&2; exit 1
fi
echo "PDFs in build/; inspect visually and approve author metadata before submission."
