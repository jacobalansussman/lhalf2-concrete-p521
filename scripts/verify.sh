#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

echo "=== 1. Lake build ==="
lake build LHalf2Concrete Statement Compare

echo "=== 2. Zero-cheat scan (excluding Challenge.lean) ==="
if grep -rnE '(^|[[:space:]])(sorry|admit|axiom|unsafe|implemented_by|native_decide|sorryAx|ofReduceBool)\b' \
    LHalf2Concrete.lean LHalf2Concrete/ Statement.lean Compare.lean; then
  echo "ERROR: Forbidden cheat token found!"
  exit 1
fi
echo "ZERO cheat tokens found."

echo "=== 3. Strict -DautoImplicit=false -DwarningAsError=true ==="
for f in Statement.lean LHalf2Concrete/LHalf2PrecisionFloor.lean LHalf2Concrete/PfaffianDiffusionBarrier.lean LHalf2Concrete/WHTEntanglementBarrier.lean LHalf2Concrete/StabilizerMagicBarrier.lean LHalf2Concrete/HybridQuantumLHalf2.lean LHalf2Concrete/SignProblemMCBarrier.lean LHalf2Concrete/ConcreteSecp256k1Budget.lean LHalf2Concrete/BitcoinFp12CRTHarvest.lean LHalf2Concrete/CubicMetaplecticBarrier.lean LHalf2Concrete/SerreTatePadicAndAGPWidth.lean LHalf2Concrete/EisensteinShellSparsity.lean LHalf2Concrete/PadeTightContinuation.lean LHalf2Concrete/IsogenyGraphSmoothness.lean LHalf2Concrete/HigherGenusWeilDescent.lean LHalf2Concrete/ConcreteSecp256k1Benchmark.lean LHalf2Concrete/BitcoinP521AndTensorRank.lean LHalf2Concrete.lean Compare.lean; do
  echo "  Checking $f ..."
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f"
done

echo "=== 4. Challenge.lean compiles cleanly ==="
lake build Challenge

echo "=== 5. Fresh independent kernel replay (leanchecker) ==="
lake env leanchecker --verbose --fresh Compare

echo "=== ALL VERIFICATION CHECKS PASSED ==="
