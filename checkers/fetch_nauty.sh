#!/usr/bin/env bash
# Download (or reuse) nauty 2.8.9, check its SHA-256, extract it into checkers/nauty2_8_9
# and build geng plus the object files that the callback checker links against.
# Set NAUTY_TARBALL=/path/to/nauty2_8_9.tar.gz to use a local copy instead of downloading.
set -euo pipefail
cd "$(dirname "$0")"
URL="https://pallini.di.uniroma1.it/nauty2_8_9.tar.gz"
SHA="c97ab42bf48796a86a598bce3e9269047ca2b32c14fc23e07208a244fe52c4ee"
TARBALL="${NAUTY_TARBALL:-nauty2_8_9.tar.gz}"

sha256() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d' ' -f1; }

if [ -x nauty2_8_9/geng ] && [ -f nauty2_8_9/gtoolsW.o ]; then
  echo "nauty 2.8.9 already built"; exit 0
fi
if [ ! -f "$TARBALL" ]; then
  echo "downloading $URL"
  curl -fsSL -o nauty2_8_9.tar.gz "$URL"
  TARBALL=nauty2_8_9.tar.gz
fi
[ "$(sha256 "$TARBALL")" = "$SHA" ] || { echo "fetch_nauty.sh: SHA-256 mismatch for $TARBALL" >&2; exit 1; }
rm -rf nauty2_8_9
tar xzf "$TARBALL"
cd nauty2_8_9
./configure > configure.log 2>&1
make -j4 geng > make.log 2>&1
for o in gtoolsW.o nautyW1.o nautilW1.o naugraphW1.o schreier.o naurng.o; do
  [ -f "$o" ] || { echo "fetch_nauty.sh: $o was not built" >&2; exit 1; }
done
echo "nauty 2.8.9 built: $(pwd)/geng"
