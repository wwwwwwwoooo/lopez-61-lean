#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
lean --version
out=.checks/thresholds
mkdir -p "$out"
lean -DwarningAsError=true -o "$out/Lopez61.olean" Lopez61.lean
export LEAN_PATH="$PWD/$out"
lean -DwarningAsError=true -o "$out/Thresholds.olean" Thresholds.lean
leanchecker --verbose Thresholds
echo 'Thresholds checked successfully.'
