# Concrete Classical and 40-Qubit Hybrid `L_ℓ[1/2, 2]` Budgets for secp256k1, NIST P-384, and P-521: Self-Dual Lattices, Four Simulation Barriers, and Prime-Field Obstructions

Standalone Lean 4 formalization packaged for the Palomar Registry (`formalization.yaml` v0.4), accompanying the live preprint [`hexagon:2612.06900v1`](https://hexagonmath.org/works/2612.06900) and the initial v1 [Prove2.me verified DAG](https://prove2.me/theorems/d873c96d-d81a-511f-b366-634c6702f50e). Whereas Section 7 of live `hexagon:2612.06900v1` and the linked Prove2.me DAG reflect the initial v1 formalization (16 modules / 10 elementary zero-custom-definition statements and concrete cost-table arithmetic witnesses), this upgraded 6-module Palomar release retires those elementary/witness modules and proves **six strictly stronger, general mathematical theorems** underlying the paper's core sections.

## Environment Pins
- **Lean toolchain:** `leanprover/lean4:v4.37.1`
- **Mathlib commit:** `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- **Comparator config:** `comparator.json` (`Challenge` vs `LHalf2Concrete`)

## Six Headline Challenge Theorems (`Challenge.lean` ↔ `LHalf2Concrete`)
1. `LHalf2Concrete.lhalf2_saddle_point_optimality` (`LHalf2Concrete/SaddlePointOptimality.lean`) — Strictly generalizes Sec. 1.3 (Eq. 1), Sec. 3 (Thm. 3.1), and Sec. 5.1 (Thm. 5.1) of `2612.06900v1` to exact real-analysis minimax saddle-point optimality `2 * exp(sqrt(a * b * L)) ≤ exp(a * x) + exp(b * L / x)`, uniqueness of the minimizer `x = sqrt(b * L / a)`, and exact classical `L_q[1/2, 2]` vs. Grover `L_q[1/2, √2]` instantiations for all `q > exp(exp 1)` and `B > 1`.
2. `LHalf2Concrete.a2_eisenstein_isodual_min_norm_and_primes` (`LHalf2Concrete/EisensteinA2Isodual.lean`) — Strictly generalizes Sec. 4.1–4.2 (Thms. 4.1 & 4.2) of `2612.06900v1`: proves `gramA2.det = 3`, sharp shortest nonzero vector `λ₁²(A_2) = 2` (attained at `![1, 0]`), explicit unimodular `GL_2(ℤ)` scaled self-duality `Uᵀ * gramA2 * U * gramA2 = 3 • I₂` (upgrading Thm. 4.2's scalar `3τ² = 4`), and the general prime `p ≡ 2 (mod 3)` Eisenstein norm divisibility obstruction via quadratic reciprocity (generalizing Thm. 4.1(3)'s `p = 2` case).
3. `LHalf2Concrete.d4_hurwitz_isodual_and_min_norm` (`LHalf2Concrete/HurwitzD4Isodual.lean`) — Strictly generalizes Sec. 6.1 (Thm. 6.1) of `2612.06900v1`: proves `gramD4.det = 4`, sharp shortest nonzero vector `λ₁²(D_4) = 2` (attained at `![1, 0, 0, 0]`), and explicit unimodular `GL_4(ℤ)` scaled self-duality `Vᵀ * gramD4 * V * gramD4 = 2 • I₄` (verified numerically via Poisson duality in `2612.06900v1`).
4. `LHalf2Concrete.wht_parseval_and_uncertainty_principle` (`LHalf2Concrete/WHTParsevalUncertainty.lean`) — Strictly strengthens Sec. 2.3 (Prop. 2.3) of `2612.06900v1` from finite butterfly norm preservation / MPS RAM inequalities to exact `n`-qubit Walsh–Hadamard (`wht`) Parseval `∑ u, (wht n f u)² = 2^n * ∑ x, (f x)²` and the general Donoho–Stark support uncertainty principle `2^n ≤ |supp(f)| * |supp(wht n f)|` for every `n : ℕ`.
5. `LHalf2Concrete.sign_problem_exponential_variance_blowup` (`LHalf2Concrete/SignProblemVarianceBlowup.lean`) — Strictly strengthens Sec. 2.5 (Prop. 2.5) of `2612.06900v1` by proving exact `m`-layer signed-measure product factorization and deriving exponential average-sign collapse `|Z| ≤ ρ^m * Z_abs` and relative variance blowup `(1/ρ)^(2m) - 1 ≤ (Z_abs / Z)² - 1 = (1 - (Z / Z_abs)²) / (Z / Z_abs)²` directly from per-layer cancellation `ρ` (whereas Prop. 2.5 assumed `Ξ² ≥ c₀ 2^r` as a hypothesis).
6. `LHalf2Concrete.coprime_torsion_direct_sum_splitting` (`LHalf2Concrete/CoprimeTorsionSplitting.lean`) — Strictly generalizes Sec. 5.2 (Thm. 5.2) of `2612.06900v1` from commutative-ring linearity `ℓ · (k · P_can + ε) = ℓ · ε` to unique Bézout coprime torsion direct-sum decomposition `∃! p : A × A, x = p.1 + p.2 ∧ ℓ • p.1 = 0 ∧ q • p.2 = 0` plus canonical-lift error orthogonality `ℓ • x = ℓ • p.2` in any `AddCommGroup A`.

The three transparent public helper definitions (`LHalf2Concrete.gramA2`, `LHalf2Concrete.gramD4`, `LHalf2Concrete.wht`) have identical names, namespaces, types, and bodies in `Challenge.lean` and `LHalf2Concrete`. Companion empirical scripts and C99 benchmarks are provided in `experiments/`.

## Repository Structure & Verification
- `Challenge.lean` — Standalone challenge interface importing only Mathlib (`sorry` lives exclusively here).
- `LHalf2Concrete.lean` & `LHalf2Concrete/*.lean` — Six self-contained proof modules (each `< 200` lines, starting with `module`).
- `Compare.lean` — Kernel dependency audit (`#print axioms`) and entry point for fresh independent kernel replay (`leanchecker --verbose --fresh Compare`).
- `scripts/verify.sh` — Full verification suite: builds `LHalf2Concrete`, `Compare`, and `Challenge`; scans for forbidden cheat tokens (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `sorryAx`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`); checks all non-challenge modules with `-DautoImplicit=false -DwarningAsError=true`; verifies exact structural `Expr` equality, `ConstantInfo` kinds (`defnInfo`/`thmInfo`), and programmatic axiom subset checks (`⊆ [propext, Classical.choice, Quot.sound]`) between `Challenge` and `LHalf2Concrete`; and runs `lake env leanchecker --verbose --fresh Compare`.

```bash
lake exe cache get
bash scripts/verify.sh
```

## License
Apache-2.0
