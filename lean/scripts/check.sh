#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ ${1:-} == --test ]]; then exec python3 -B scripts/audit.py --test; fi
if (( $# != 0 )); then echo "Usage: scripts/check.sh [--test]" >&2; exit 2; fi
(cd .. && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS)
python3 -B scripts/audit.py --scan
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    if [[ -L .lake/packages || -L .lake/packages/mathlib ]]; then
        echo 'Mathlib.olean missing in linked dependency directory' >&2
        exit 1
    fi
    lake exe cache get
fi
lake --no-cache build
python3 -B scripts/audit.py
lake --no-cache comparator
echo 'PASS. Build, mapped declarations, axiom dependencies and comparison.'
