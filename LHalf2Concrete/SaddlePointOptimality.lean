module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Real-Analysis `L_q[1/2, c]` Minimax Saddle Point & Classical-to-Grover Shift

Proves the exact minimax saddle-point optimality theorem for the two-term subexponential
complexity functional `x ↦ exp(a * x) + exp(b * L / x)` over `x > 0`, including:
1. Global sharp lower bound `2 * exp(sqrt(a * b * L)) ≤ exp(a * x) + exp(b * L / x)`.
2. Exact uniqueness of the minimizer: equality holds iff `x = sqrt(b * L / a)`.
3. Exact instantiations for `q > exp(exp 1)` and smoothness bound `B > 1` giving both
   the classical `L_q[1/2, 2]` floor (`a = 2, b = 2`) and the Grover-accelerated
   `L_q[1/2, √2]` floor (`a = 1, b = 2`).
-/

@[expose] public section

namespace LHalf2Concrete

private lemma am_gm_exp (u v : ℝ) :
    2 * Real.exp ((u + v) / 2) ≤ Real.exp u + Real.exp v := by
  have hsq : 0 ≤ (Real.exp (u / 2) - Real.exp (v / 2)) ^ 2 := sq_nonneg _
  have h1 : Real.exp (u / 2) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (v / 2) ^ 2 = Real.exp v := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (u / 2) * Real.exp (v / 2) = Real.exp ((u + v) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  nlinarith

private lemma am_gm_exp_eq_iff (u v : ℝ) :
    Real.exp u + Real.exp v = 2 * Real.exp ((u + v) / 2) ↔ u = v := by
  constructor
  · intro heq
    have h1 : Real.exp (u / 2) ^ 2 = Real.exp u := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (v / 2) ^ 2 = Real.exp v := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (u / 2) * Real.exp (v / 2) = Real.exp ((u + v) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsq : (Real.exp (u / 2) - Real.exp (v / 2)) ^ 2 = 0 := by nlinarith
    have hsub : Real.exp (u / 2) - Real.exp (v / 2) = 0 := sq_eq_zero_iff.mp hsq
    have hexp : Real.exp (u / 2) = Real.exp (v / 2) := sub_eq_zero.mp hsub
    have hhalf : u / 2 = v / 2 := Real.exp_injective hexp
    linarith
  · intro h
    subst h
    have : (u + u) / 2 = u := by ring
    rw [this]; ring

private lemma am_gm_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.sqrt (u * v) ≤ (u + v) / 2 := by
  have hsq : 0 ≤ (Real.sqrt u - Real.sqrt v) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt u ^ 2 = u := Real.sq_sqrt (le_of_lt hu)
  have h2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt (le_of_lt hv)
  have h3 : Real.sqrt u * Real.sqrt v = Real.sqrt (u * v) :=
    (Real.sqrt_mul (le_of_lt hu) v).symm
  nlinarith

private lemma am_gm_pos_eq_iff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u + v) / 2 = Real.sqrt (u * v) ↔ u = v := by
  constructor
  · intro heq
    have h1 : Real.sqrt u ^ 2 = u := Real.sq_sqrt (le_of_lt hu)
    have h2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt (le_of_lt hv)
    have h3 : Real.sqrt u * Real.sqrt v = Real.sqrt (u * v) :=
      (Real.sqrt_mul (le_of_lt hu) v).symm
    have hsq : (Real.sqrt u - Real.sqrt v) ^ 2 = 0 := by nlinarith
    have hsub : Real.sqrt u = Real.sqrt v := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hsq2 := congrArg (· ^ 2) hsub
    rw [h1, h2] at hsq2
    exact hsq2
  · intro h
    subst h
    rw [Real.sqrt_mul_self (le_of_lt hu)]
    ring

private lemma saddle_lower_bound (a b L x : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hx : 0 < x) :
    2 * Real.exp (Real.sqrt (a * b * L)) ≤ Real.exp (a * x) + Real.exp (b * L / x) := by
  have hu : 0 < a * x := mul_pos ha hx
  have hv : 0 < b * L / x := div_pos (mul_pos hb hL) hx
  have hprod : (a * x) * (b * L / x) = a * b * L := by
    have hne : x ≠ 0 := ne_of_gt hx
    field_simp [hne]
  have h1 : Real.sqrt (a * b * L) ≤ (a * x + b * L / x) / 2 := by
    rw [← hprod]
    exact am_gm_pos hu hv
  have h2 : 2 * Real.exp (Real.sqrt (a * b * L)) ≤ 2 * Real.exp ((a * x + b * L / x) / 2) := by
    linarith [Real.exp_le_exp.mpr h1]
  exact le_trans h2 (am_gm_exp (a * x) (b * L / x))

private lemma saddle_eq_iff (a b L x : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hx : 0 < x) :
    Real.exp (a * x) + Real.exp (b * L / x) = 2 * Real.exp (Real.sqrt (a * b * L)) ↔
      x = Real.sqrt (b * L / a) := by
  have hu : 0 < a * x := mul_pos ha hx
  have hv : 0 < b * L / x := div_pos (mul_pos hb hL) hx
  have hprod : (a * x) * (b * L / x) = a * b * L := by
    have hne : x ≠ 0 := ne_of_gt hx
    field_simp [hne]
  constructor
  · intro heq
    have h1 : Real.sqrt (a * b * L) ≤ (a * x + b * L / x) / 2 := by
      rw [← hprod]; exact am_gm_pos hu hv
    have h2 : 2 * Real.exp (Real.sqrt (a * b * L)) ≤ 2 * Real.exp ((a * x + b * L / x) / 2) := by
      linarith [Real.exp_le_exp.mpr h1]
    have h3 : 2 * Real.exp ((a * x + b * L / x) / 2) ≤ Real.exp (a * x) + Real.exp (b * L / x) :=
      am_gm_exp (a * x) (b * L / x)
    have hmid : Real.exp (a * x) + Real.exp (b * L / x) =
        2 * Real.exp ((a * x + b * L / x) / 2) := by linarith
    have hax : a * x = b * L / x := (am_gm_exp_eq_iff _ _).mp hmid
    have hxsq : x ^ 2 = b * L / a := by
      have ha0 : a ≠ 0 := ne_of_gt ha
      have hx0 : x ≠ 0 := ne_of_gt hx
      field_simp [ha0, hx0] at hax ⊢
      linarith
    have hsqrt := congrArg Real.sqrt hxsq
    rwa [Real.sqrt_sq (le_of_lt hx)] at hsqrt
  · intro hxval
    have hpos : 0 ≤ b * L / a := le_of_lt (div_pos (mul_pos hb hL) ha)
    have hxsq : x ^ 2 = b * L / a := by
      rw [hxval, Real.sq_sqrt hpos]
    have hax : a * x = b * L / x := by
      have ha0 : a ≠ 0 := ne_of_gt ha
      have hx0 : x ≠ 0 := ne_of_gt hx
      field_simp [ha0, hx0] at hxsq ⊢
      linarith
    have havg : (a * x + b * L / x) / 2 = Real.sqrt (a * b * L) := by
      rw [← hprod]
      exact (am_gm_pos_eq_iff hu hv).mpr hax
    rw [← havg]
    exact (am_gm_exp_eq_iff (a * x) (b * L / x)).mpr hax

/-- **Theorem 1 (Exact Real-Analysis `L_q[1/2, c]` Minimax Saddle Point & Classical-to-Grover Shift):**
1. Global sharp lower bound `2 * exp(sqrt(a * b * L)) ≤ exp(a * x) + exp(b * L / x)`.
2. Exact uniqueness of the minimizer `x = sqrt(b * L / a)`.
3. Exact classical `L_q[1/2, 2]` and quantum Grover `L_q[1/2, √2]` instantiations for all
   `q > exp(exp 1)` and smoothness bounds `B > 1`. -/
theorem lhalf2_saddle_point_optimality :
    (∀ a b L x : ℝ, 0 < a → 0 < b → 0 < L → 0 < x →
      2 * Real.exp (Real.sqrt (a * b * L)) ≤ Real.exp (a * x) + Real.exp (b * L / x)) ∧
    (∀ a b L x : ℝ, 0 < a → 0 < b → 0 < L → 0 < x →
      (Real.exp (a * x) + Real.exp (b * L / x) = 2 * Real.exp (Real.sqrt (a * b * L)) ↔
        x = Real.sqrt (b * L / a))) ∧
    (∀ q B : ℝ, Real.exp (Real.exp 1) < q → 1 < B →
      2 * Real.exp (2 * Real.sqrt (Real.log q * Real.log (Real.log q))) ≤
        B ^ 2 + Real.exp (2 * Real.log q * Real.log (Real.log q) / Real.log B) ∧
      2 * Real.exp (Real.sqrt 2 * Real.sqrt (Real.log q * Real.log (Real.log q))) ≤
        B + Real.exp (2 * Real.log q * Real.log (Real.log q) / Real.log B)) := by
  refine ⟨saddle_lower_bound, saddle_eq_iff, ?_⟩
  intro q B hq hB
  have hq_pos : 0 < q := lt_trans (Real.exp_pos _) hq
  have hlogq_gt : Real.exp 1 < Real.log q := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hq
    rwa [Real.log_exp] at h1
  have hlogq_pos : 0 < Real.log q := lt_trans (Real.exp_pos _) hlogq_gt
  have hloglogq_gt : (1 : ℝ) < Real.log (Real.log q) := by
    have h1 := Real.log_lt_log (Real.exp_pos 1) hlogq_gt
    rwa [Real.log_exp] at h1
  have hloglogq_pos : 0 < Real.log (Real.log q) := lt_trans zero_lt_one hloglogq_gt
  have hL : 0 < Real.log q * Real.log (Real.log q) := mul_pos hlogq_pos hloglogq_pos
  have hB_pos : 0 < B := lt_trans zero_lt_one hB
  have hx : 0 < Real.log B := Real.log_pos hB
  constructor
  · have hcl := saddle_lower_bound 2 2 (Real.log q * Real.log (Real.log q)) (Real.log B)
      (by norm_num) (by norm_num) hL hx
    have hsqrt : Real.sqrt (2 * 2 * (Real.log q * Real.log (Real.log q))) =
        2 * Real.sqrt (Real.log q * Real.log (Real.log q)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 * 2),
        show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hexpB : Real.exp (2 * Real.log B) = B ^ 2 := by
      rw [show (2 : ℝ) * Real.log B = Real.log B + Real.log B by ring,
        Real.exp_add, Real.exp_log hB_pos, sq]
    rw [hsqrt, hexpB, ← mul_assoc] at hcl
    exact hcl
  · have hqgr := saddle_lower_bound 1 2 (Real.log q * Real.log (Real.log q)) (Real.log B)
      (by norm_num) (by norm_num) hL hx
    have hsqrt : Real.sqrt (1 * 2 * (Real.log q * Real.log (Real.log q))) =
        Real.sqrt 2 * Real.sqrt (Real.log q * Real.log (Real.log q)) := by
      rw [one_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexpB : Real.exp (1 * Real.log B) = B := by
      rw [one_mul, Real.exp_log hB_pos]
    rw [hsqrt, hexpB, ← mul_assoc] at hqgr
    exact hqgr

end LHalf2Concrete

end
