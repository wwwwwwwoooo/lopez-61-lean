#!/usr/bin/env bash
# Verify the standalone proof using the installed Lean toolchain.
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH
mode=${1:-plain}
case "$mode" in
  plain|--fresh|--cross) ;;
  *) echo 'Usage: bash verify.sh [--fresh|--cross]' >&2; exit 2 ;;
esac
run() {
  printf '\n$'
  printf ' %s' "$@"
  printf '\n'
  "$@"
  printf '[exit 0]\n'
}
run lean --version
if [[ $mode == plain ]]; then
  run lean -DwarningAsError=true Lopez61.lean
  exit 0
fi
# Keep each version's .olean in its own directory.
out=".checks/$(lean --version | awk '{gsub(/,/, "", $3);print $3}')"
mkdir -p "$out"
run lean -DwarningAsError=true -o "$out/Lopez61.olean" Lopez61.lean
export LEAN_PATH="$PWD/$out"
if [[ $mode == --fresh ]]; then
  run leanchecker --fresh --verbose Lopez61
  exit 0
fi

# The following commands are available together in Lean 4.37.0 on Linux.
# Export the two final theorems along with their transitive dependencies.
printf '\n$ leanexport Lopez61 -- Lopez61.not_conjecture61 Lopez61.direct_counterexample > Lopez61.ndjson\n'
cd "$out"
leanexport Lopez61 -- Lopez61.not_conjecture61 Lopez61.direct_counterexample > Lopez61.ndjson
test -s Lopez61.ndjson
printf '[exit 0]\n'
run leanchecker --from-export Lopez61.ndjson
run leanchecker-paranoid --from-export Lopez61.ndjson
run lean4lean --import Lopez61.ndjson
run con-leche Lopez61.ndjson
run con-ron Lopez61.ndjson
cat > nanoda.json <<'JSON'
{
  "export_file_path": "Lopez61.ndjson",
  "num_threads": 2,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_declars": ["Lopez61.not_conjecture61", "Lopez61.direct_counterexample"],
  "pp_to_stdout": true,
  "pp_options": {"proofs": false, "width": 100},
  "print_success_message": true
}
JSON
run nanoda_bin nanoda.json
