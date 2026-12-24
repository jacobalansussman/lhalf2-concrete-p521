#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

echo "=== 1. Lake build ==="
lake build LHalf2Concrete Compare Challenge

echo "=== 2. Zero-cheat scan (excluding Challenge.lean) ==="
if grep -rnE '\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|sorryAx|ofReduceBool|ofReduceNat|trustCompiler)\b' \
    LHalf2Concrete.lean LHalf2Concrete/ Compare.lean; then
  echo "ERROR: Forbidden cheat token found!"
  exit 1
fi
echo "ZERO cheat tokens found."

echo "=== 3. Strict -DautoImplicit=false -DwarningAsError=true ==="
for f in \
    LHalf2Concrete/SaddlePointOptimality.lean \
    LHalf2Concrete/EisensteinA2Isodual.lean \
    LHalf2Concrete/HurwitzD4Isodual.lean \
    LHalf2Concrete/WHTParsevalUncertainty.lean \
    LHalf2Concrete/SignProblemVarianceBlowup.lean \
    LHalf2Concrete/CoprimeTorsionSplitting.lean \
    LHalf2Concrete.lean Compare.lean; do
  echo "  Checking $f ..."
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f"
done

echo "=== 4. Structural Expr, ConstantInfo kind & axiom subset check (Challenge vs LHalf2Concrete) ==="
trap 'rm -f /tmp/check_expr_eq_a.lean' EXIT
cat << 'EOF' > /tmp/check_expr_eq_a.lean
import Lean

open Lean

def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

def checkDefExact (envC envS : Environment) (name : Name) : IO Unit := do
  let some c1 := envC.find? name | throw (IO.userError s!"Missing in Challenge: {name}")
  let some c2 := envS.find? name | throw (IO.userError s!"Missing in LHalf2Concrete: {name}")
  match c1, c2 with
  | .defnInfo d1, .defnInfo d2 =>
    if d1.levelParams != d2.levelParams then
      throw (IO.userError s!"levelParams mismatch for def {name}: {d1.levelParams} vs {d2.levelParams}")
    if d1.type != d2.type then
      throw (IO.userError s!"TYPE EXPR MISMATCH for def {name}")
    if d1.value != d2.value then
      throw (IO.userError s!"VALUE EXPR MISMATCH for def {name}")
    IO.println s!"  EXACT DEF MATCH (defnInfo): {name}"
  | _, _ =>
    throw (IO.userError s!"Expected ConstantInfo.defnInfo in both Challenge and LHalf2Concrete for {name}")

def checkThmExact (envC envS : Environment) (name : Name) : IO Unit := do
  let some c1 := envC.find? name | throw (IO.userError s!"Missing in Challenge: {name}")
  let some c2 := envS.find? name | throw (IO.userError s!"Missing in LHalf2Concrete: {name}")
  match c1, c2 with
  | .thmInfo t1, .thmInfo t2 =>
    if t1.levelParams != t2.levelParams then
      throw (IO.userError s!"levelParams mismatch for thm {name}: {t1.levelParams} vs {t2.levelParams}")
    if t1.type != t2.type then
      throw (IO.userError s!"TYPE EXPR MISMATCH for thm {name}")
    let (axioms, _) ← Core.CoreM.toIO (Lean.collectAxioms name)
      { fileName := "<check_expr_eq_a>", fileMap := default } { env := envS }
    for ax in axioms do
      if !allowedAxioms.contains ax then
        throw (IO.userError s!"FORBIDDEN AXIOM {ax} used by {name}!")
    IO.println s!"  EXACT THM MATCH (thmInfo, axioms={axioms.toList}): {name}"
  | _, _ =>
    throw (IO.userError s!"Expected ConstantInfo.thmInfo in both Challenge and LHalf2Concrete for {name}")

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let envC ← importModules #[{ module := `Challenge }] {} (loadExts := false)
  let envS ← importModules #[{ module := `LHalf2Concrete }] {} (loadExts := false)
  for d in [`LHalf2Concrete.gramA2, `LHalf2Concrete.gramD4, `LHalf2Concrete.wht] do
    checkDefExact envC envS d
  for t in [
    `LHalf2Concrete.lhalf2_saddle_point_optimality,
    `LHalf2Concrete.a2_eisenstein_isodual_min_norm_and_primes,
    `LHalf2Concrete.d4_hurwitz_isodual_and_min_norm,
    `LHalf2Concrete.wht_parseval_and_uncertainty_principle,
    `LHalf2Concrete.sign_problem_exponential_variance_blowup,
    `LHalf2Concrete.coprime_torsion_direct_sum_splitting
  ] do
    checkThmExact envC envS t
  IO.println "ALL 3 HELPER DEFS (defnInfo) AND ALL 6 THEOREMS (thmInfo, axioms <= [propext, Classical.choice, Quot.sound]) PASSED!"
EOF
lake env lean --run /tmp/check_expr_eq_a.lean
rm -f /tmp/check_expr_eq_a.lean

echo "=== 5. Fresh independent kernel replay (leanchecker) ==="
lake env leanchecker --verbose --fresh Compare

echo "=== ALL VERIFICATION CHECKS PASSED ==="
