#!/bin/sh
# Downloads Erich Friedman's page "Problem of the Month (November 2006)" to src/1106.html.
# code/table_full_v2.py reads the two pentomino tables from this file. The page is not included in this
# repository because it is not ours. The copy used for the paper was retrieved on 2026-12-04; its SHA-256 is
#   b976ab28add63d15880204b8018fd37abdede367f89226e2b17785cb615b5e3d
# Run from the repository root or from src/.
cd "$(dirname "$0")" || exit 1
curl -sSL https://erich-friedman.github.io/mathmagic/1106.html -o 1106.html || exit 1
expected=b976ab28add63d15880204b8018fd37abdede367f89226e2b17785cb615b5e3d
if command -v shasum >/dev/null 2>&1; then
  actual=$(shasum -a 256 1106.html | cut -d' ' -f1)
else
  actual=$(sha256sum 1106.html | cut -d' ' -f1)
fi
if [ "$actual" = "$expected" ]; then
  echo "src/1106.html: same as the copy used for the paper"
else
  echo "src/1106.html: differs from the copy used for the paper (sha256 $actual); the page may have changed"
fi
