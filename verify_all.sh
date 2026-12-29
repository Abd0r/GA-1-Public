#!/usr/bin/env bash
set -euo pipefail

# ==============================================================================
# GA-1 Public Independent Verification Script
# ==============================================================================
# Usage:
#   ./verify_all.sh              # Default: --full (token audit + GA1 + all 95 modules)
#   ./verify_all.sh --full       # Token audit + lake build GA1 + all 95 modules
#   ./verify_all.sh --quick      # Token audit + lake build GA1 + 17 flagship modules (#62,#63,#65,#67,#68,#69,#70,#71,#72,#73,#89,#90,#91,#92,#93,#94,#95)
#   ./verify_all.sh --audit-only # Step 1 only: zero-sorry / zero-admit / zero-native_decide / zero-custom-axiom scan
# ==============================================================================

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_DIR="$SCRIPT_DIR/lean"

MODE="full"
case "${1:-}" in
  ""|"--full")
    MODE="full"
    ;;
  "--quick")
    MODE="quick"
    ;;
  "--audit-only")
    MODE="audit-only"
    ;;
  "-h"|"--help")
    sed -n '4,12p' "$0"
    exit 0
    ;;
  *)
    echo "Unknown option: $1" >&2
    echo "Usage: $0 [--full | --quick | --audit-only]" >&2
    exit 2
    ;;
esac

echo "=============================================================================="
echo " GA-1 Public Verification Suite  (mode: $MODE)"
echo "=============================================================================="

# ------------------------------------------------------------------------------
# Step 1: Zero-sorry / zero-admit / zero-native_decide / zero-custom-axiom audit
# ------------------------------------------------------------------------------
echo ""
echo "[Step 1/2] Auditing all Lean 4 source files for forbidden tokens..."

python3 - "$LEAN_DIR" <<'PYEOF'
import os
import re
import sys

lean_dir = sys.argv[1]
roots = [
    os.path.join(lean_dir, "GA1.lean"),
    os.path.join(lean_dir, "GA1"),
    os.path.join(lean_dir, "CoEvolutionaryLeash"),
]

lean_files = []
for root in roots:
    if os.path.isfile(root) and root.endswith(".lean"):
        lean_files.append(root)
    elif os.path.isdir(root):
        for dirpath, _, filenames in os.walk(root):
            for fn in sorted(filenames):
                if fn.endswith(".lean"):
                    lean_files.append(os.path.join(dirpath, fn))

lean_files.sort()

def strip_lean_comments_and_strings(src: str) -> str:
    """Strip nested Lean block comments /- ... -/, line comments -- ..., and string literals,
    preserving newlines so line numbers remain exact."""
    out = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append("\n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            elif ch == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_?!")):
                # Handle Lean character literals like '"', '\\', '\n' without confusing identifier primes (x')
                if i + 2 < n and src[i + 1] != "\\" and src[i + 1] != "'" and src[i + 1] != "\n" and src[i + 2] == "'":
                    out.append("   ")
                    i += 3
                elif i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                    out.append("    ")
                    i += 4
                else:
                    out.append(ch)
                    i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)

FORBIDDEN_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("custom axiom", re.compile(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|local|scoped)\s+)*axiom\b")),
]

violations = []
for path in lean_files:
    with open(path, "r", encoding="utf-8") as f:
        raw = f.read()
    cleaned = strip_lean_comments_and_strings(raw)
    lines = cleaned.splitlines()
    rel = os.path.relpath(path, lean_dir)
    for lineno, line in enumerate(lines, start=1):
        for label, pat in FORBIDDEN_PATTERNS:
            if pat.search(line):
                violations.append((rel, lineno, label, line.strip()))

print(f"  Scanned {len(lean_files)} Lean 4 files (GA1.lean + GA1/* + CoEvolutionaryLeash/*).")
if violations:
    print(f"  FAIL: Found {len(violations)} forbidden token(s):", file=sys.stderr)
    for rel, lineno, label, text in violations:
        print(f"    {rel}:{lineno} [{label}]: {text}", file=sys.stderr)
    sys.exit(1)

print("  PASS: 0 sorry, 0 admit, 0 native_decide, 0 custom axiom declarations.")
PYEOF

if [ "$MODE" = "audit-only" ]; then
  echo ""
  echo "Token audit complete (--audit-only). Exiting 0."
  exit 0
fi

# ------------------------------------------------------------------------------
# Step 2: Lean 4 / Mathlib kernel compilation
# ------------------------------------------------------------------------------
echo ""
echo "[Step 2/2] Running Lean 4 kernel verification..."

if ! command -v lake >/dev/null 2>&1; then
  echo "ERROR: 'lake' not found on PATH. Install Lean 4 via elan: https://lean-lang.org/install/" >&2
  exit 1
fi

cd "$LEAN_DIR"

if [ ! -f ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
  echo "  Fetching prebuilt Mathlib olean cache (lake exe cache get)..."
  lake exe cache get
fi

echo ""
echo "--- Building foundational GA-1 library (lake --log-level=error build GA1) ---"
# Note: --log-level=error avoids exponential replay of Lake v4.37 module-system import warnings across GA1's 35-module DAG.
lake --log-level=error build GA1
echo "  PASS: GA1 library (318 audited declarations) compiled cleanly."

FLAGSHIP_MODULES=(
  "CoEvolutionaryLeash/RudinShapiroSym2MahlerExclusionTheorems.lean"
  "CoEvolutionaryLeash/PositiveEntropyDensityZeroAndMahlerBridgeTheorems.lean"
  "CoEvolutionaryLeash/FullMeasureCubicSeedBoundAndDyadicEnergyTheorems.lean"
  "CoEvolutionaryLeash/SparseBinomialStaircaseExclusionTheorems.lean"
  "CoEvolutionaryLeash/CoEvolvingL1BallStretchedExpExclusionTheorems.lean"
  "CoEvolutionaryLeash/SparseFamily129Geom130ExclusionTheorems.lean"
  "CoEvolutionaryLeash/StateEntropyObstructionAndReciprocityTheorems.lean"
  "CoEvolutionaryLeash/PigeonholeComplexityDualityAndDegreeDCollapseTheorems.lean"
  "CoEvolutionaryLeash/UnconditionalStretchedExpEndToEndTheorems.lean"
  "CoEvolutionaryLeash/MahlerZAdmissibleEquivalenceTheorems.lean"
  "CoEvolutionaryLeash/TwistedBinaryTernaryIntersectionTheorems.lean"
  "CoEvolutionaryLeash/HighBitZeroWallAndTargetBTheorems.lean"
  "CoEvolutionaryLeash/BeyondSturmianDioAndLCPTheorems.lean"
  "CoEvolutionaryLeash/TwoPrimeTensorAdaptiveQAndOddCharTheorems.lean"
  "CoEvolutionaryLeash/TrackBAndTargetBMahlerReductionTheorems.lean"
  "CoEvolutionaryLeash/BaumSweetSym2MahlerExclusionTheorems.lean"
  "CoEvolutionaryLeash/RudinShapiro100AndGeneralRSSym2MahlerExclusionTheorems.lean"
)

MODULES=()
if [ "$MODE" = "quick" ]; then
  echo ""
  echo "--- Verifying 17 Flagship Co-Evolutionary Leash Modules (--quick) ---"
  MODULES=("${FLAGSHIP_MODULES[@]}")
else
  echo ""
  echo "--- Verifying ALL 95 Standalone Co-Evolutionary Leash Modules (--full) ---"
  while IFS= read -r f; do
    MODULES+=("$f")
  done < <(find CoEvolutionaryLeash -maxdepth 1 -name '*.lean' | sort)
fi

PASS_COUNT=0
FAIL_COUNT=0
FAILED_FILES=()
TOTAL="${#MODULES[@]}"

TMP_LOG="$(mktemp)"
trap 'rm -f "$TMP_LOG"' EXIT

for idx in "${!MODULES[@]}"; do
  mod="${MODULES[$idx]}"
  num=$((idx + 1))
  printf "  [%2d/%2d] Checking %s ... " "$num" "$TOTAL" "$mod"
  if lake env lean "$mod" >"$TMP_LOG" 2>&1; then
    echo "PASS"
    PASS_COUNT=$((PASS_COUNT + 1))
  else
    echo "FAIL"
    cat "$TMP_LOG" >&2
    FAIL_COUNT=$((FAIL_COUNT + 1))
    FAILED_FILES+=("$mod")
  fi
done

echo ""
echo "=============================================================================="
echo " Verification Summary ($MODE)"
echo "   Foundational GA-1: PASS"
echo "   Co-Evolutionary Leash Modules: $PASS_COUNT PASS / $FAIL_COUNT FAIL (out of $TOTAL)"
echo "=============================================================================="

if [ "$FAIL_COUNT" -ne 0 ]; then
  echo "Failed modules:" >&2
  for f in "${FAILED_FILES[@]}"; do
    echo "  - $f" >&2
  done
  exit 1
fi

exit 0
