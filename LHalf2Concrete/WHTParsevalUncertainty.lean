module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact `n`-Qubit Walsh–Hadamard Parseval Identity & Support Uncertainty Principle

Defines the unnormalized `n`-qubit Walsh–Hadamard transform `wht` on functions `(Fin n → Bool) → ℝ`
and proves for EVERY `n : ℕ` and EVERY `f : (Fin n → Bool) → ℝ`:
1. Exact `n`-qubit Parseval identity: `∑ u, (wht n f u)² = 2^n * ∑ x, (f x)²`.
2. Exact `n`-qubit support uncertainty principle (Donoho–Stark / sparse-WHT simulation barrier):
   if `f` is not identically zero, then `2^n ≤ |supp(f)| * |supp(wht n f)|`.
-/

@[expose] public section

open scoped Classical

namespace LHalf2Concrete

/-- Unnormalized `n`-qubit Walsh–Hadamard transform on `(Fin n → Bool) → ℝ`. -/
def wht (n : ℕ) (f : (Fin n → Bool) → ℝ) (u : Fin n → Bool) : ℝ :=
  ∑ x : Fin n → Bool,
    (if (Finset.univ.filter (fun i : Fin n => u i && x i)).card % 2 = 0 then (1 : ℝ) else -1) * f x

private def whtSign {n : ℕ} (u x : Fin n → Bool) : ℝ :=
  if (Finset.univ.filter (fun i : Fin n => u i && x i)).card % 2 = 0 then (1 : ℝ) else -1

private lemma whtSign_eq_neg_one_pow {n : ℕ} (u x : Fin n → Bool) :
    whtSign u x = (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin n => u i && x i)).card := by
  unfold whtSign
  set k := (Finset.univ.filter (fun i : Fin n => u i && x i)).card
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmod : k % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]
    rw [hm, ← two_mul, pow_mul]
    norm_num
  · have hmod : k % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceIte]
    rw [hm, pow_succ, pow_mul]
    norm_num

private lemma whtSign_eq_prod {n : ℕ} (u x : Fin n → Bool) :
    whtSign u x = ∏ i : Fin n, if (u i && x i) then (-1 : ℝ) else 1 := by
  rw [whtSign_eq_neg_one_pow]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

private lemma whtSign_mul {n : ℕ} (u x y : Fin n → Bool) :
    whtSign u x * whtSign u y =
      ∏ i : Fin n, if (u i && (x i != y i)) then (-1 : ℝ) else 1 := by
  rw [whtSign_eq_prod, whtSign_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases u i <;> cases x i <;> cases y i <;> norm_num

private lemma sum_whtSign_mul {n : ℕ} (x y : Fin n → Bool) :
    ∑ u : Fin n → Bool, whtSign u x * whtSign u y = if x = y then (2 : ℝ) ^ n else 0 := by
  have h1 : ∑ u : Fin n → Bool, whtSign u x * whtSign u y =
      ∑ u : Fin n → Bool, ∏ i : Fin n, (if (u i && (x i != y i)) then (-1 : ℝ) else 1) := by
    refine Finset.sum_congr rfl fun u _ => whtSign_mul u x y
  rw [h1, ← Fintype.prod_sum (fun i b => if (b && (x i != y i)) then (-1 : ℝ) else 1)]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases hx : x i₀ <;> cases hy : y i₀
    · exact absurd (hx.trans hy.symm) hi₀
    · norm_num
    · norm_num
    · exact absurd (hx.trans hy.symm) hi₀

private lemma wht_parseval (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    ∑ u : Fin n → Bool, (wht n f u) ^ 2 = (2 : ℝ) ^ n * ∑ x : Fin n → Bool, (f x) ^ 2 := by
  have hexpand : ∀ u : Fin n → Bool,
      (wht n f u) ^ 2 =
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (whtSign u x * whtSign u y) * (f x * f y) := by
    intro u
    rw [sq]
    change (∑ x, whtSign u x * f x) * (∑ y, whtSign u y * f y) = _
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  calc
    ∑ u : Fin n → Bool, (wht n f u) ^ 2
        = ∑ u : Fin n → Bool, ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            (whtSign u x * whtSign u y) * (f x * f y) :=
          Finset.sum_congr rfl fun u _ => hexpand u
    _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (∑ u : Fin n → Bool, whtSign u x * whtSign u y) * (f x * f y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
    _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (if x = y then (2 : ℝ) ^ n else 0) * (f x * f y) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [sum_whtSign_mul]
    _ = ∑ x : Fin n → Bool, (2 : ℝ) ^ n * (f x) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [sq]
    _ = (2 : ℝ) ^ n * ∑ x : Fin n → Bool, (f x) ^ 2 := by
          rw [Finset.mul_sum]

private lemma wht_uncertainty (n : ℕ) (f : (Fin n → Bool) → ℝ)
    (hne : ∃ x : Fin n → Bool, f x ≠ 0) :
    2 ^ n ≤
      (Finset.univ.filter (fun x : Fin n → Bool => f x ≠ 0)).card *
      (Finset.univ.filter (fun u : Fin n → Bool => wht n f u ≠ 0)).card := by
  set Sf := Finset.univ.filter (fun x : Fin n → Bool => f x ≠ 0)
  set Sw := Finset.univ.filter (fun u : Fin n → Bool => wht n f u ≠ 0)
  have hS_sum : ∑ x ∈ Sf, (f x) ^ 2 = ∑ x : Fin n → Bool, (f x) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : f x = 0 <;> simp [hx]
  have hW_sum : ∑ u ∈ Sw, (wht n f u) ^ 2 = ∑ u : Fin n → Bool, (wht n f u) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : wht n f u = 0 <;> simp [hu]
  have hpoint : ∀ u : Fin n → Bool,
      (wht n f u) ^ 2 ≤ (Sf.card : ℝ) * ∑ x : Fin n → Bool, (f x) ^ 2 := by
    intro u
    have hw : wht n f u = ∑ x ∈ Sf, whtSign u x * f x := by
      change ∑ x : Fin n → Bool, whtSign u x * f x = _
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : f x = 0 <;> simp [hx]
    have habs : |wht n f u| ≤ ∑ x ∈ Sf, |f x| := by
      rw [hw]
      calc |∑ x ∈ Sf, whtSign u x * f x|
          ≤ ∑ x ∈ Sf, |whtSign u x * f x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x ∈ Sf, |f x| := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [abs_mul]
            have h1 : |whtSign u x| = 1 := by
              unfold whtSign; split_ifs <;> norm_num
            rw [h1, one_mul]
    have hsq1 : (wht n f u) ^ 2 ≤ (∑ x ∈ Sf, |f x|) ^ 2 := by
      rw [← sq_abs (wht n f u)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hcs : (∑ x ∈ Sf, |f x|) ^ 2 ≤ (Sf.card : ℝ) * ∑ x ∈ Sf, |f x| ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsq2 : ∑ x ∈ Sf, |f x| ^ 2 = ∑ x : Fin n → Bool, (f x) ^ 2 := by
      rw [← hS_sum]
      refine Finset.sum_congr rfl fun x _ => sq_abs (f x)
    rw [hsq2] at hcs
    exact le_trans hsq1 hcs
  have hsum_le :
      (2 : ℝ) ^ n * ∑ x : Fin n → Bool, (f x) ^ 2 ≤
        (Sw.card : ℝ) * ((Sf.card : ℝ) * ∑ x : Fin n → Bool, (f x) ^ 2) := by
    rw [← wht_parseval n f, ← hW_sum]
    calc ∑ u ∈ Sw, (wht n f u) ^ 2
        ≤ ∑ _u ∈ Sw, ((Sf.card : ℝ) * ∑ x : Fin n → Bool, (f x) ^ 2) :=
          Finset.sum_le_sum fun u _ => hpoint u
      _ = (Sw.card : ℝ) * ((Sf.card : ℝ) * ∑ x : Fin n → Bool, (f x) ^ 2) := by
          simp
  have hE_pos : 0 < ∑ x : Fin n → Bool, (f x) ^ 2 := by
    rcases hne with ⟨x₀, hx₀⟩
    exact Finset.sum_pos' (fun x _ => sq_nonneg (f x)) ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
  have hreal : (2 : ℝ) ^ n ≤ (Sf.card : ℝ) * (Sw.card : ℝ) := by
    have hmul : (2 : ℝ) ^ n * ∑ x : Fin n → Bool, (f x) ^ 2 ≤
        ((Sf.card : ℝ) * (Sw.card : ℝ)) * ∑ x : Fin n → Bool, (f x) ^ 2 := by
      linarith
    exact le_of_mul_le_mul_right hmul hE_pos
  exact_mod_cast hreal

/-- **Theorem 4 (Exact `n`-Qubit Walsh–Hadamard Parseval Identity & Support Uncertainty Principle):**
For every `n : ℕ` and every real function `f : (Fin n → Bool) → ℝ`:
1. `∑ u, (wht n f u)² = 2^n * ∑ x, (f x)²`.
2. If `f` is nonzero, then `2^n ≤ |supp(f)| * |supp(wht n f)|`. -/
theorem wht_parseval_and_uncertainty_principle (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    (∑ u : Fin n → Bool, (wht n f u) ^ 2 = (2 : ℝ) ^ n * ∑ x : Fin n → Bool, (f x) ^ 2) ∧
    ((∃ x : Fin n → Bool, f x ≠ 0) →
      2 ^ n ≤
        (Finset.univ.filter (fun x : Fin n → Bool => f x ≠ 0)).card *
        (Finset.univ.filter (fun u : Fin n → Bool => wht n f u ≠ 0)).card) :=
  ⟨wht_parseval n f, wht_uncertainty n f⟩

end LHalf2Concrete

end
