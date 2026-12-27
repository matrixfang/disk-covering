#!/bin/sh
# Build all registered results and audit the dependencies of each case.
set -eu
cd "$(dirname "$0")/.."
lake build DiskCovering

log=$(mktemp)
trap 'rm -f "$log"' EXIT
check_case() {
    file="audits/$1.lean"
    lake env lean "$file" > "$log" || { cat "$log"; exit 1; }
    awk -v main="$2" -v total="$3" -f scripts/check-axioms.awk "$file" "$log"
}

# Case, public theorem, expected number of distinct reports.
check_case N11 global11 796
check_case N21 Cover21.global21 1281
check_case N22 Cover22.global22 445

# Run independent kernel ConstantInfo-DAG and theorem-signature audit.
lake env lean audits/KernelAudit.lean
