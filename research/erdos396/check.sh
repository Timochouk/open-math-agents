#!/usr/bin/env bash
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
fc=$(cd "${1:?Provide a disposable checkout of the pinned Formal Conjectures repository}" && pwd)
pin=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["meta"]["upstreamCommit"])' "$root/data/catalog.json")
if [[ "$(git -C "$fc" rev-parse HEAD)" != "$pin" ]]; then
  echo "Expected Formal Conjectures at $pin." >&2
  exit 1
fi

cd "$fc"
mkdir -p OMAReductions
for id in \
  Erdos396.erdos_396.R2 \
  Erdos396.erdos_396.R2.H2.R2 \
  Erdos396.erdos_396.R2.H2.R2.H2.R2 \
  Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2 \
  Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1 \
  Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H2.R1
do
  cp "$root/reductions/$id.lean" "OMAReductions/R_${id//./_}.lean"
done
if ! grep -qx 'name = "OMAReductions"' lakefile.toml; then
  printf '\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n' >> lakefile.toml
fi

module=R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1
lake build "OMAReductions.$module"

audit() {
  local file=$1 log
  shift
  log=$(mktemp)
  lake env lean -DwarningAsError=true "$file" 2>&1 | tee "$log"
  python3 - "$log" "$@" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf-8")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for theorem in sys.argv[2:]:
    report = re.search(
        rf"^'{re.escape(theorem)}' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
        log,
        flags=re.MULTILINE,
    )
    if report is None:
        sys.exit(f"Missing axiom audit for {theorem}")
    used = {axiom.strip() for axiom in (report[1] or "").split(",")} - {""}
    if used - allowed:
        sys.exit(f"Unexpected axioms in {theorem}: {', '.join(sorted(used - allowed))}")
PY
  rm -f -- "$log"
}

# Compare the standalone statement to the imported reduction by kernel conversion.
audit_file=$(mktemp "$fc/Erdos396PublicationAudit.XXXXXXXX.lean")
trap 'rm -f -- "$audit_file"' EXIT
{
  printf 'import OMAReductions.%s\n' "$module"
  cat "$here/Erdos396Disproof.lean"
  printf '\nset_option maxRecDepth 12000 in\n'
  printf 'theorem Erdos396PublishedTarget.disproof : ¬ OMA.%s.H2 :=\n' "$module"
  printf '  Erdos396Counterexample.disproof\n\n'
  printf '#print axioms Erdos396PublishedTarget.disproof\n'
} > "$audit_file"
audit "$audit_file" Erdos396Counterexample.disproof Erdos396PublishedTarget.disproof

audit "$here/Erdos396DigitTail.lean" \
  Erdos396DigitTail.uniform_tail \
  Erdos396DigitTail.geometric_bound \
  Erdos396DigitTail.conditional_tail \
  Erdos396DigitTail.count_residues \
  Erdos396DigitTail.valid_window_of_dvd

audit "$here/Erdos396PrimeBand.lean" Erdos396PrimeBand.sum_reciprocals_le_two
