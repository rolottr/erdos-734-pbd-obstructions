#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --check --strict --quiet SHA256SUMS
python3 checks/audit.py --index | diff -u THEOREMS.md -
if grep -nE '\b(sorr[y]|admi[t]|native_decid[e]|axiom|unsafe)\b' *.lean constructions/*.lean; then
  echo "Disallowed Lean source" >&2
  exit 1
fi
python3 checks/verify_734_witnesses.py
python3 checks/verify_734_witnesses.py --self-test

python3 checks/generation.py
python3 checks/grids.py
check_control() {
  local result
  python3 "$@" --self-test --control
  if result=$(python3 "$@" --self-test); then
    echo "Missed a planted fault in $*" >&2
    exit 1
  else
    [[ $? == 10 && "$result" == "VIOLATION: "* ]] || exit 1
    echo "Caught expected fault in $*"
  fi
}
check_control checks/generation.py
check_control checks/grids.py
for case_name in --pasch --field --rectangle; do
  check_control checks/grids.py "$case_name"
done

verify_project() (
  cd "$1"
  lean --version
  if [[ "$1" == "." ]]; then
    if [[ ! -e .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Real/Sqrt.olean ]]; then
      mapfile -t imports < <(awk '/^public import Mathlib\./ {print $3}' PBD734.lean)
      lake exe cache get "${imports[@]}" \
        Mathlib.Combinatorics.Hypergraph.Basic Mathlib.Combinatorics.SetFamily.Intersecting \
        Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.Sort Mathlib.Data.ENat.Lattice
    fi
    lake build PBD734
  else
    if [[ ! -e .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
      lake exe cache get
    fi
    # Limit concurrent elaboration of modules importing all of Mathlib.
    lake build Group Ladder
    lake build AffineTrace
    lake build Profile Secants
    lake build Many Rigid
    lake build Pairs Square
    lake build Corners Counts
    lake build
  fi
  modules=(*.lean)
  python3 "$root/checks/audit.py"
  # Bound memory used by kernel replay when several modules import Mathlib.
  modules=("${modules[@]%.lean}")
  for ((i=0; i<${#modules[@]}; i+=3)); do
    echo "Replaying ${modules[*]:i:3}"
    lake env leanchecker "${modules[@]:i:3}"
  done
)

root=$PWD
case "${1:-all}" in
  all) verify_project .; verify_project constructions ;;
  structural) verify_project . ;;
  constructions) verify_project constructions ;;
  *) echo "Usage: ./verify.sh [structural|constructions]" >&2; exit 2 ;;
esac
sha256sum --check --strict --quiet SHA256SUMS
echo "PASS Erdős #734 (${1:-all})"
