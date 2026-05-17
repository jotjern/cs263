#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
MD="$ROOT/report.md"
PDF="$ROOT/report.pdf"
BODY="$ROOT/report.body.html"
HTML="$ROOT/report.html"
CHROME="${CHROME:-/opt/homebrew/bin/chromium}"

if [[ ! -f "$MD" ]]; then
  echo "Missing report source: $MD" >&2
  exit 1
fi

if [[ ! -x "$CHROME" ]]; then
  echo "Chromium not found or not executable at $CHROME" >&2
  echo "Set CHROME=/path/to/chromium and rerun." >&2
  exit 1
fi

cleanup() {
  rm -f "$BODY" "$HTML"
}
trap cleanup EXIT

npx --yes marked -i "$MD" -o "$BODY" --gfm

node - "$BODY" "$HTML" <<'NODE'
const fs = require('fs');

const [bodyPath, htmlPath] = process.argv.slice(2);
const body = fs.readFileSync(bodyPath, 'utf8');
const html = `<!doctype html>
<html>
<head>
<meta charset="utf-8">
<title>Verified Compilation for a Small Expression Language in Lean</title>
<style>
@page { size: Letter; margin: 0.75in 0.85in; }
:root { color-scheme: light; }
body {
  font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Helvetica, Arial, sans-serif;
  font-size: 11.5pt;
  line-height: 1.45;
  color: #202124;
  max-width: 7.2in;
  margin: 0 auto;
}
h1, h2, h3 { color: #111827; line-height: 1.2; page-break-after: avoid; }
h1 { font-size: 21pt; margin: 0 0 0.35in; border-bottom: 1px solid #d1d5db; padding-bottom: 0.18in; }
h2 { font-size: 14.5pt; margin: 0.24in 0 0.09in; }
p { margin: 0 0 0.1in; }
ul { margin: 0.04in 0 0.12in 0.23in; padding-left: 0.18in; }
li { margin: 0.02in 0; }
pre, code { font-family: "SFMono-Regular", Consolas, "Liberation Mono", Menlo, monospace; }
code { font-size: 0.92em; background: #f3f4f6; padding: 0.06em 0.22em; border-radius: 3px; }
pre { background: #f8fafc; border: 1px solid #e5e7eb; border-radius: 6px; padding: 0.11in 0.13in; overflow-wrap: break-word; white-space: pre-wrap; page-break-inside: avoid; }
pre code { background: transparent; padding: 0; border-radius: 0; font-size: 9.5pt; }
a { color: #1d4ed8; text-decoration: none; }
</style>
</head>
<body>
${body}
</body>
</html>`;

fs.writeFileSync(htmlPath, html);
NODE

"$CHROME" \
  --headless \
  --disable-gpu \
  --no-sandbox \
  --no-pdf-header-footer \
  --print-to-pdf="$PDF" \
  "file://$HTML"

echo "Wrote $PDF"
