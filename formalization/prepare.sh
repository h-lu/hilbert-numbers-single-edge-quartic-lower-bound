#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# The quartic companion publishes these compatibility edits for Lean 4.36.
# Materialize them only in this project's private dependency directory.
sha256sum --check --quiet vendor/SHA256SUMS
if [[ ! -d .deps/hilbert16 ]]; then
  mkdir -p .deps
  stage=$(mktemp -d .deps/.stage-XXXXXXXX)
  trap 'rm -rf -- "$stage"' EXIT
  revision=45c42d03ac134216ecc9f448831e73edfd129331
  curl -fsSL --retry 3 "https://codeload.github.com/AscendFoam/hilbert16-power-lower-bound-lean/tar.gz/$revision" -o "$stage/source.tar.gz"
  echo "e9e37086e345274ef5fc49d018b26a4df3a40495a3437743d4d706b72c442e65  $stage/source.tar.gz" | sha256sum --check --quiet
  mkdir "$stage/tree"
  tar -xzf "$stage/source.tar.gz" --strip-components=1 -C "$stage/tree"
  patch -s -d "$stage/tree" -p1 < vendor/quartic/lean-4.36.patch
  mv -T "$stage/tree" .deps/hilbert16
fi
digest=$(find .deps/hilbert16/lean -name .lake -prune -o -type f \( -name '*.lean' -o -name lean-toolchain \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum)
[[ ${digest%% *} == e62129d95a18e809d936049f82b937659023c91a10a283f9ce2ba03b817abb74 ]]
