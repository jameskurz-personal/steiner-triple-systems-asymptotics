#!/usr/bin/env bash
# lean/verify_all.sh: source hygiene, strict Lean 4.37.0 build (--wfail),
# leanchecker kernel replay, strict 45-theorem axiom audit, and kernel comparator.
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

SKIP_BUILD=0
BUILD_ONLY=0
KEEP_BUILD=0
JOBS="${LEAN_NUM_THREADS:-}"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --skip-build) SKIP_BUILD=1 ;;
    --build-only) BUILD_ONLY=1 ;;
    --keep-build) KEEP_BUILD=1 ;;
    --jobs=*) JOBS="${1#--jobs=}" ;;
    --jobs)
      [[ $# -ge 2 ]] || { echo "--jobs needs a positive integer" >&2; exit 2; }
      JOBS="$2"
      shift
      ;;
    *) echo "Unknown option: $1" >&2; exit 2 ;;
  esac
  shift
done

if [[ "$SKIP_BUILD" -eq 1 && "$BUILD_ONLY" -eq 1 ]]; then
  echo "--skip-build and --build-only exclude each other" >&2
  exit 2
fi

echo "=== Gate 1: Source hygiene (zero sorry/admit/axiom/native_decide/unsafe outside PalomarChallenge.lean)"
if grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe)\b' StsV4/ StsV4.lean PalomarSolution.lean Audit.lean; then
  echo "HYGIENE FAILED: forbidden token found outside PalomarChallenge.lean" >&2
  exit 1
fi
for f in $(find StsV4 -name '*.lean') StsV4.lean PalomarChallenge.lean PalomarSolution.lean Audit.lean scripts/KernelComparator.lean; do
  if [[ "$(head -n 1 "$f")" != "module" ]]; then
    echo "HYGIENE FAILED: missing 'module' header on line 1 of $f" >&2
    exit 1
  fi
done
echo "  PASS: source hygiene and Lean 4 module headers (69 Lean files)"

if [[ "$SKIP_BUILD" -eq 0 ]]; then
  echo "=== Gate 2: Strict Lean 4.37.0 build (--wfail on proof targets + PalomarChallenge spec)"
  if [[ "$KEEP_BUILD" -eq 0 ]]; then
    lake exe cache get || true
  fi
  if [[ -n "$JOBS" ]]; then
    LEAN_NUM_THREADS="$JOBS" lake build --wfail StsV4 PalomarSolution Audit
    LEAN_NUM_THREADS="$JOBS" lake build PalomarChallenge
  else
    lake build --wfail StsV4 PalomarSolution Audit
    lake build PalomarChallenge
  fi
  echo "  PASS: lake build --wfail StsV4 PalomarSolution Audit + PalomarChallenge"
fi

if [[ "$BUILD_ONLY" -eq 1 ]]; then
  echo "Build-only verification passed."
  exit 0
fi

echo "=== Gate 3: Independent kernel replay (leanchecker, LEAN_NUM_THREADS=1)"
LEAN_NUM_THREADS=1 lake env leanchecker PalomarSolution
LEAN_NUM_THREADS=1 lake env leanchecker StsV4
LEAN_NUM_THREADS=1 lake env leanchecker Audit
echo "  PASS: leanchecker PalomarSolution, StsV4, and Audit"

echo "=== Gate 4: Strict standard-axiom audit (Audit.lean, 45 flagship declarations)"
OUT="$(lake env lean Audit.lean 2>&1)"
echo "$OUT"
python3 - "$OUT" <<'PY'
import re, sys
out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = []
for line in out.splitlines():
    m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
    if m:
        name = m.group(1)
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        bad = axs - allowed
        if bad:
            print(f"AXIOM AUDIT FAILED: {name} uses disallowed axioms {sorted(bad)}", file=sys.stderr)
            sys.exit(1)
        seen.append(name)
if len(seen) != 45 or len(set(seen)) != 45:
    print(f"AXIOM AUDIT FAILED: expected 45 distinct declarations, got {len(seen)} ({len(set(seen))} unique)", file=sys.stderr)
    sys.exit(1)
print(f"  PASS: all {len(seen)} flagship declarations depend strictly on {sorted(allowed)}")
PY

echo "=== Gate 5: Kernel-level statement comparator (PalomarChallenge vs PalomarSolution)"
lake env lean --run scripts/KernelComparator.lean comparator_sts_v4.json
echo "  PASS: 11 of 11 challenge statements matched identically in the kernel"
