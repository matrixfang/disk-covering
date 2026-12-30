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
check_case N22 Cover22.global22 183

# Check the direct n=22 proof in isolation from the other cases.
lake env lean audits/Direct22.lean

# Run independent kernel ConstantInfo-DAG and theorem-signature audit.
lake env lean audits/KernelAudit.lean

# Separate environment for the independent 23-disc proof.
lake env python3 scripts/verify23.py

# Restore the compact 24-disc certificates and verify their isolated closure.
python3 -B scripts/verify24.py
