#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
sha256sum --quiet --check SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONUTF8=1
python3 -BO validation/map.py
zstd -qdc validation/separation.ndjson.zst > "$tmp/separation.ndjson"
head -1 validation/export.sha256 > "$tmp/export.sha256"
(cd "$tmp" && sha256sum -c export.sha256)
python3 -BO validation/coverage.py "$tmp/separation.ndjson" validation/targets.txt > "$tmp/coverage.log"
diff -u validation/report/coverage.log "$tmp/coverage.log"
cat "$tmp/coverage.log"
for code in checks/*.py; do
  python3 -BO "$code" > "$tmp/result"
  diff -u "${code%.py}.log" "$tmp/result"
  echo "Matched $code"
done
if [[ ${1:-} = --tex ]]; then
  export SOURCE_DATE_EPOCH=1798588800 FORCE_SOURCE_DATE=1 TZ=UTC
  for pass in 1 2 3; do
    pdflatex -halt-on-error -no-shell-escape -interaction=nonstopmode -output-directory="$tmp" double.tex > "$tmp/pass$pass.txt" || { tail -40 "$tmp/pass$pass.txt"; exit 1; }
  done
  if grep -E 'Warning|Overfull|undefined references' "$tmp/pass3.txt"; then exit 1; fi
  grep 'Output written' "$tmp/pass3.txt"
  sha256sum double.pdf "$tmp/double.pdf"
  cmp double.pdf "$tmp/double.pdf"
  echo 'The rebuilt PDF is byte-identical.'
fi
