#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build ElevenProof
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean Audit.lean > "$log" || { cat "$log"; exit 1; }
awk '
NR == FNR && /^#print axioms / { expected["\047" $3 "\047"] = 1; next }
NR == FNR { next }
/ depends on axioms: / {
  if (!($1 in expected) || $0 !~ / depends on axioms: \[propext, Classical.choice, Quot.sound\]$/) {
    print "Unexpected report:", $0
    bad = 1
  }
  delete expected[$1]
  count++
  if ($1 == "\047global11\047") { print; main = 1 }
}
END {
  for (name in expected) { print "Missing report:", name; bad = 1 }
  if (bad || !main || count != 780) exit 1
  print count, "axiom reports verified"
}' Audit.lean "$log"
