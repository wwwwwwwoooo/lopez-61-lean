#!/usr/bin/env bash
# Verify the Mathlib formalization, including the unbounded-gap theorem.
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH
fetch=false
fresh=false
for arg in "$@"; do
  case "$arg" in
    --fetch) fetch=true ;;
    --fresh) fresh=true ;;
    *) echo 'Usage: bash verify.sh [--fetch] [--fresh]' >&2; exit 2 ;;
  esac
done
run() {
  printf '\n$'
  printf ' %s' "$@"
  printf '\n'
  "$@"
  printf '[exit 0]\n'
}
run lean --version
if $fetch; then
  # Download just the imported Mathlib modules and their dependencies.
  modules=$(awk '/^import Mathlib\./ {print $2}' Lopez/*.lean | LC_ALL=C sort -u)
  # Each line is a module name.
  # shellcheck disable=SC2086
  run lake exe cache get $modules
fi
run lake --wfail build
run lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false Audit.lean
run lake env leanchecker --verbose Lopez
if $fresh; then
  run lake env leanchecker --fresh --verbose Lopez
fi
