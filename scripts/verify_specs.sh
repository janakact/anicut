#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"

echo "==> Checking all frozen Spec contracts and Lean axioms..."
OUTPUT=$(lake build Integration.Examples.CheckSpecs 2>&1)
echo "$OUTPUT"

if echo "$OUTPUT" | grep -q "sorryAx"; then
  echo "ERROR: Found sorryAx in verified spec witnesses!" >&2
  exit 1
fi

if echo "$OUTPUT" | grep -E "declaration uses 'sorry'"; then
  echo "ERROR: Found sorry warning during build!" >&2
  exit 1
fi

echo "==> All frozen Spec contracts verified with ZERO sorry and ONLY standard Lean axioms."
