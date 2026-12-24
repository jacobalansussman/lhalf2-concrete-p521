module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Signed-Measure Monte Carlo Variance Identity & Exponential `m`-Layer Blowup

Proves for every layer width `N > 0`, depth `m : ℕ`, layer signed-weight family
`w : Fin m → Fin N → ℝ`, and per-layer cancellation factor `ρ > 0`:
1. Exact product factorization of the partition sum `Z = ∑ x, ∏ r, w r (x r)` and the
   bosonic/absolute weight sum `Z_abs = ∑ x, |∏ r, w r (x r)|`.
2. Exponential average-sign collapse `|Z| ≤ ρ^m * Z_abs`.
3. Exact relative variance blowup `(1/ρ)^(2m) - 1 ≤ (Z_abs / Z)² - 1` and exact variance
   identity `(Z_abs / Z)² - 1 = (1 - (Z / Z_abs)²) / (Z / Z_abs)²`.
-/

@[expose] public section

namespace LHalf2Concrete

/-- **Theorem 5 (Exact Signed-Measure Monte Carlo Variance Identity & Exponential `m`-Layer Blowup):**
If every layer `r : Fin m` satisfies `0 < ∑ i, |w r i|` and `|∑ i, w r i| ≤ ρ * ∑ i, |w r i|`,
then the product signed measure `W x = ∏ r, w r (x r)` factorizes exactly, collapses exponentially
in average sign (`|Z| ≤ ρ^m * Z_abs`), and suffers exponential Monte Carlo relative variance blowup
`(1 / ρ)^(2m) - 1 ≤ (Z_abs / Z)² - 1 = (1 - (Z / Z_abs)²) / (Z / Z_abs)²`. -/
theorem sign_problem_exponential_variance_blowup
    (N m : ℕ) (hN : 0 < N) (w : Fin m → Fin N → ℝ) (ρ : ℝ)
    (hρ0 : 0 < ρ)
    (hpos : ∀ r : Fin m, 0 < ∑ i : Fin N, |w r i|)
    (hcancel : ∀ r : Fin m, |∑ i : Fin N, w r i| ≤ ρ * ∑ i : Fin N, |w r i|) :
    let W : (Fin m → Fin N) → ℝ := fun x => ∏ r : Fin m, w r (x r)
    let Z : ℝ := ∑ x : Fin m → Fin N, W x
    let Z_abs : ℝ := ∑ x : Fin m → Fin N, |W x|
    (Z = ∏ r : Fin m, ∑ i : Fin N, w r i) ∧
    (Z_abs = ∏ r : Fin m, ∑ i : Fin N, |w r i|) ∧
    (|Z| ≤ ρ ^ m * Z_abs) ∧
    (Z ≠ 0 →
      (1 / ρ) ^ (2 * m) - 1 ≤ (Z_abs / Z) ^ 2 - 1 ∧
      (Z_abs / Z) ^ 2 - 1 = (1 - (Z / Z_abs) ^ 2) / (Z / Z_abs) ^ 2) := by
  have _ := hN
  dsimp only
  have hZ : ∑ x : Fin m → Fin N, (∏ r : Fin m, w r (x r)) =
      ∏ r : Fin m, ∑ i : Fin N, w r i :=
    (Fintype.prod_sum w).symm
  have hZabs : ∑ x : Fin m → Fin N, |∏ r : Fin m, w r (x r)| =
      ∏ r : Fin m, ∑ i : Fin N, |w r i| := by
    have h1 : ∀ x : Fin m → Fin N, |∏ r : Fin m, w r (x r)| = ∏ r : Fin m, |w r (x r)| :=
      fun x => Finset.abs_prod Finset.univ (fun r => w r (x r))
    simp_rw [h1]
    exact (Fintype.prod_sum (fun r i => |w r i|)).symm
  have hcollapse : |∑ x : Fin m → Fin N, ∏ r : Fin m, w r (x r)| ≤
      ρ ^ m * ∑ x : Fin m → Fin N, |∏ r : Fin m, w r (x r)| := by
    rw [hZ, hZabs, Finset.abs_prod]
    calc ∏ r : Fin m, |∑ i : Fin N, w r i|
        ≤ ∏ r : Fin m, (ρ * ∑ i : Fin N, |w r i|) := by
          refine Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) (fun r _ => hcancel r)
      _ = (∏ _r : Fin m, ρ) * ∏ r : Fin m, ∑ i : Fin N, |w r i| :=
          Finset.prod_mul_distrib
      _ = ρ ^ m * ∏ r : Fin m, ∑ i : Fin N, |w r i| := by
          simp
  refine ⟨hZ, hZabs, hcollapse, ?_⟩
  intro hZne
  set Z : ℝ := ∑ x : Fin m → Fin N, ∏ r : Fin m, w r (x r)
  set Z_abs : ℝ := ∑ x : Fin m → Fin N, |∏ r : Fin m, w r (x r)|
  have hZabs_pos : 0 < Z_abs := by
    rw [show Z_abs = ∏ r : Fin m, ∑ i : Fin N, |w r i| from hZabs]
    exact Finset.prod_pos fun r _ => hpos r
  have hZabs_ne : Z_abs ≠ 0 := ne_of_gt hZabs_pos
  have habsZ_pos : 0 < |Z| := abs_pos.mpr hZne
  have hρm_pos : 0 < ρ ^ m := pow_pos hρ0 m
  have hratio : (1 / ρ) ^ m ≤ Z_abs / |Z| := by
    rw [one_div, inv_pow, le_div_iff₀ habsZ_pos]
    have hmul := mul_le_mul_of_nonneg_left hcollapse (inv_nonneg.mpr (le_of_lt hρm_pos))
    have hsimp : (ρ ^ m)⁻¹ * (ρ ^ m * Z_abs) = Z_abs := by
      field_simp [ne_of_gt hρm_pos]
    linarith
  have hsq : ((1 / ρ) ^ m) ^ 2 ≤ (Z_abs / |Z|) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hratio 2
  have hpow : ((1 / ρ) ^ m) ^ 2 = (1 / ρ) ^ (2 * m) := by
    rw [← pow_mul, mul_comm]
  have hdivsq : (Z_abs / |Z|) ^ 2 = (Z_abs / Z) ^ 2 := by
    rw [div_pow, div_pow, sq_abs]
  constructor
  · linarith
  · field_simp [hZne, hZabs_ne]

end LHalf2Concrete

end
