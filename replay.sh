#!/usr/bin/env bash
# End-to-end replay script for M16 (Sharp Affine Granville-Langevin d >= 2,
# Arbitrary-Degree Stormer-Mahler S-Unit Polynomials, Full S-Integral & Integer
# Schinzel-Tijdeman Superelliptic Equations, S-Integral k-Full Polynomial Values,
# and Sharp S-Integral GPF Bounds, Lean v4.36.0).
#
# Required environment variables:
#   LEAN_PATH    Must include pinned Mathlib and built lsernau/abc-lean (Theorems.Vojta,
#                Theorems.Bridge.Radical, Theorems.Bridge.ProjectiveLine,
#                Theorems.Bridge.ProjectiveLineHeights, Lib.NumberField.Place.LogBound).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/m16-sintegral-superelliptic-replay.XXXXXXXX")
printf 'Writing .olean outputs to %s\n' "$out"
mkdir -p "$out/M16"

: "${LEAN_PATH:?Set LEAN_PATH with pinned Mathlib and built lsernau/abc-lean}"
export LEAN_PATH="$out:$LEAN_PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version

check_mod() {
  local mod="$1"
  printf 'Checking M16/%s.lean\n' "$mod"
  (cd "$here" && lean -j"$LEAN_NUM_THREADS" -R "$here" -o "$out/M16/$mod.olean" "M16/$mod.lean")
}

for unit in Statement VojtaHomog SIntegralSuperelliptic Audit; do
  check_mod "$unit"
done

printf 'Checking M16.lean\n'
(cd "$here" && lean -j"$LEAN_NUM_THREADS" -R "$here" -o "$out/M16.olean" "M16.lean")

printf '\nALL 4 M16 MODULES + ROOT + AXIOM AUDIT PASSED!\n'
