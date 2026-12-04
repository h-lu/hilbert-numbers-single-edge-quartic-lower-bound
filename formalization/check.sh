#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .work
./prepare.sh
sha256sum --quiet --check pins.sha256
[[ $(lean --githash) == 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 ]]

# Lake materializes the locked checkouts when an empty workspace is used.
if [[ ! -e .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache" lake exe cache get Mathlib
fi
python3 - <<'PY'
import json
import pathlib
import subprocess
for pkg in json.loads(pathlib.Path('lake-manifest.json').read_text())['packages']:
    if pkg['type'] == 'git':
        root = pathlib.Path('.lake/packages') / pkg['name']
        head = subprocess.check_output(['git', '-C', root, 'rev-parse', 'HEAD'], text=True).strip()
        if head != pkg['rev']:
            raise SystemExit(f"{pkg['name']} expected {pkg['rev']}, found {head}")
        subprocess.run(['git', '-C', root, 'diff', '--quiet', 'HEAD', '--'], check=True)
PY
if [[ ${1:-} == --clean ]]; then
  lake clean waterdrop quarticHilbert hilbert16 TauCeti
elif [[ $# != 0 ]]; then
  echo "Usage: ./check.sh [--clean]" >&2
  exit 2
fi

if rg -n -w 'sorry|admit|native_decide|axiom|opaque|unsafe' Waterdrop Waterdrop.lean; then
  echo "A forbidden declaration or proof escape appears in a project source." >&2
  exit 1
fi
lean --version
lake --version
lake build Waterdrop
lake env lean -DwarningAsError=true Audit.lean
# Separate address spaces keep replay independent of elaborator session state.
lake env bash -euc '
  export LEAN_NUM_THREADS=1
  check_module() {
    local source=$1
    local module=${source%.lean}
    lean -DwarningAsError=true "$source"
    leanchecker --verbose "${module//\//.}"
  }
  while IFS= read -r -d "" source; do
    check_module "$source"
  done < <(find Waterdrop -type f -name "*.lean" -print0 | LC_ALL=C sort -z)
  lean -DwarningAsError=true Waterdrop.lean
  lean -DwarningAsError=true ReplayRoot.lean
  echo "replayed Waterdrop through LeanChecker.replayFromImports"
  for upstream in SparseLienard.Interval QuarticHilbert.RootContinuation PlanarDynamics.FlightIntegral \
    PlanarDynamics.PositiveClock PlanarDynamics.SimpleZeroBrackets PlanarDynamics.NestTransport PlanarDynamics.FirstReturn SmoothFirstReturn \
    Probe.AngularLift PlanarDynamics.RadialGraph TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic \
    Mathlib.Analysis.Calculus.ImplicitContDiff TauCeti.RingTheory.MvPolynomial.Finrank Paper.Geometry.PolynomialJacobian \
    Mathlib.MeasureTheory.Function.Jacobian Mathlib.MeasureTheory.Integral.DivergenceTheorem \
    Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors Mathlib.Algebra.MvPolynomial.NoZeroDivisors \
    Mathlib.Algebra.MvPolynomial.PDeriv Mathlib.RingTheory.MvPolynomial.Homogeneous \
    Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Analysis.SpecificLimits.Basic; do
    leanchecker --verbose "$upstream"
  done
'
echo "All project source, kernel and axiom checks passed."
