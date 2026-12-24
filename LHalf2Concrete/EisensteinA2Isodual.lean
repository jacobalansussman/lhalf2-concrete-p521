module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Eisenstein `A_2` Lattice: Determinant, Shortest Vector, `GL_2(ℤ)` Isoduality, and Prime `p ≡ 2 (mod 3)` Norm Obstruction

Defines the `2 × 2` Gram matrix `gramA2 = !![2, -1; -1, 2]` of the Eisenstein hexagonal lattice `A_2`
and proves:
1. `gramA2.det = 3`.
2. Sharp shortest-vector bound `λ₁²(A_2) = 2`, attained at `![1, 0]`.
3. Exact `GL_2(ℤ)` scaled self-duality (`A_2^* ≅ (1/√3) A_2`) via `U = !![1, 0; 0, -1]`.
4. Exact prime `p ≡ 2 (mod 3)` Eisenstein norm divisibility obstruction using quadratic reciprocity:
   for every prime `p ≡ 2 (mod 3)` and every `a, b : ℤ`, `p ∣ (a² - ab + b²) → p ∣ a ∧ p ∣ b ∧ p² ∣ (a² - ab + b²)`.
-/

@[expose] public section

open scoped Matrix

namespace LHalf2Concrete

/-- The `2 × 2` Gram matrix of the Eisenstein hexagonal lattice `A_2`. -/
def gramA2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

private lemma gramA2_det_eq : gramA2.det = 3 := by
  decide

private lemma gramA2_quad_expand (v : Fin 2 → ℤ) :
    ∑ i : Fin 2, ∑ j : Fin 2, v i * gramA2 i j * v j =
      2 * (v 0 ^ 2 - v 0 * v 1 + v 1 ^ 2) := by
  simp [gramA2, Fin.sum_univ_two]
  ring

private lemma gramA2_min_norm (v : Fin 2 → ℤ) (hv : v ≠ 0) :
    2 ≤ ∑ i : Fin 2, ∑ j : Fin 2, v i * gramA2 i j * v j := by
  rw [gramA2_quad_expand]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    funext i
    fin_cases i <;> simp [h]
  have h4 : 4 * (v 0 ^ 2 - v 0 * v 1 + v 1 ^ 2) = (2 * v 0 - v 1) ^ 2 + 3 * v 1 ^ 2 := by ring
  have hpos : 0 < (2 * v 0 - v 1) ^ 2 + 3 * v 1 ^ 2 := by
    rcases hne with h0 | h1
    · by_cases hv1 : v 1 = 0
      · rw [hv1]; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (2 * v 0 - v 1), sq_pos_of_ne_zero hv1]
    · nlinarith [sq_nonneg (2 * v 0 - v 1), sq_pos_of_ne_zero h1]
  omega

private lemma gramA2_isodual :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ,
      (U.det = 1 ∨ U.det = -1) ∧
      Uᵀ * gramA2 * U * gramA2 = (3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  refine ⟨!![1, 0; 0, -1], Or.inr (by decide), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma legendreSym_three_two : legendreSym 3 2 = -1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [legendreSym.eq_neg_one_iff]
  rintro ⟨r, hr⟩
  fin_cases r <;> revert hr <;> decide

private lemma legendreSym_neg_three_of_mod_three_eq_two
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p % 3 = 2) :
    legendreSym p (-3) = -1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hmul : legendreSym p (-3) = legendreSym p (-1) * legendreSym p 3 := by
    rw [show (-3 : ℤ) = (-1) * 3 by norm_num, legendreSym.mul]
  rw [hmul, legendreSym.at_neg_one hp2]
  have hp_odd : p % 2 = 1 :=
    (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hrec : ZMod.χ₄ p * legendreSym p 3 = legendreSym 3 p := by
    rcases hmod4 with h4 | h4
    · rw [ZMod.χ₄_nat_one_mod_four h4, one_mul]
      exact (legendreSym.quadratic_reciprocity_one_mod_four h4 (by decide : (3 : ℕ) ≠ 2)).symm
    · rw [ZMod.χ₄_nat_three_mod_four h4]
      have hqr := legendreSym.quadratic_reciprocity_three_mod_four h4 (by decide : 3 % 4 = 3)
      push_cast at hqr
      rw [hqr]
      ring
  rw [hrec]
  have hmod : ((p : ℤ) : ZMod 3) = ((2 : ℤ) : ZMod 3) := by
    have hnat : (p : ZMod 3) = (2 : ZMod 3) := by
      rw [← ZMod.natCast_mod p 3, hp3]
      norm_cast
    simpa using hnat
  have heq : legendreSym 3 (p : ℤ) = legendreSym 3 2 := by
    simp only [legendreSym, hmod]
  rw [heq]
  exact legendreSym_three_two

private lemma eisenstein_prime_two_mod_three
    (p : ℕ) (hp : Nat.Prime p) (hp3 : p % 3 = 2) (a b : ℤ)
    (hdvd : (p : ℤ) ∣ (a ^ 2 - a * b + b ^ 2)) :
    (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ^ 2 ∣ (a ^ 2 - a * b + b ^ 2) := by
  have hab : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
    by_cases hp2 : p = 2
    · subst hp2
      have hzero : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
      have hmod : (a : ZMod 2) ^ 2 - (a : ZMod 2) * (b : ZMod 2) + (b : ZMod 2) ^ 2 = 0 := by
        simpa using hzero
      have hab2 : (a : ZMod 2) = 0 ∧ (b : ZMod 2) = 0 := by
        have hdec : ∀ x y : ZMod 2, x ^ 2 - x * y + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
        exact hdec (a : ZMod 2) (b : ZMod 2) hmod
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp hab2.1,
             (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hab2.2⟩
    · have : Fact p.Prime := ⟨hp⟩
      have hzero : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
      have hmod : (a : ZMod p) ^ 2 - (a : ZMod p) * (b : ZMod p) + (b : ZMod p) ^ 2 = 0 := by
        simpa using hzero
      have hb_zero : (b : ZMod p) = 0 := by
        by_contra hb_ne
        have hsq : (2 * (a : ZMod p) - (b : ZMod p)) ^ 2 = (-3 : ZMod p) * (b : ZMod p) ^ 2 := by
          linear_combination 4 * hmod
        have hissq : IsSquare ((-3 : ℤ) : ZMod p) := by
          refine ⟨(2 * (a : ZMod p) - (b : ZMod p)) * (b : ZMod p)⁻¹, ?_⟩
          have hmul : ((2 * (a : ZMod p) - (b : ZMod p)) * (b : ZMod p)⁻¹) *
              ((2 * (a : ZMod p) - (b : ZMod p)) * (b : ZMod p)⁻¹) =
              (2 * (a : ZMod p) - (b : ZMod p)) ^ 2 * ((b : ZMod p) ^ 2)⁻¹ := by
            ring
          rw [hmul, hsq, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hb_ne), mul_one]
          norm_cast
        have hleg := legendreSym_neg_three_of_mod_three_eq_two p hp2 hp3
        exact ((legendreSym.eq_neg_one_iff p).mp hleg) hissq
      have ha_zero : (a : ZMod p) = 0 := by
        rw [hb_zero] at hmod
        have ha2 : (a : ZMod p) ^ 2 = 0 := by simpa using hmod
        exact sq_eq_zero_iff.mp ha2
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha_zero,
             (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb_zero⟩
  rcases hab with ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩
  refine ⟨⟨ka, hka⟩, ⟨kb, hkb⟩, ⟨ka ^ 2 - ka * kb + kb ^ 2, ?_⟩⟩
  rw [hka, hkb]
  ring

/-- **Theorem 2 (Eisenstein `A_2` Lattice: Determinant, Shortest Vector, `GL_2(ℤ)` Isoduality, and Prime `p ≡ 2 (mod 3)` Obstruction):**
Proves `det(gramA2) = 3`, shortest nonzero norm `λ₁² = 2` attained at `![1, 0]`, exact `GL_2(ℤ)`
scaled self-duality `Uᵀ * gramA2 * U * gramA2 = 3 • I`, and the prime `p ≡ 2 (mod 3)` Eisenstein
norm divisibility obstruction via quadratic reciprocity. -/
theorem a2_eisenstein_isodual_min_norm_and_primes :
    gramA2.det = 3 ∧
    (∀ v : Fin 2 → ℤ, v ≠ 0 →
      2 ≤ ∑ i : Fin 2, ∑ j : Fin 2, v i * gramA2 i j * v j) ∧
    (∑ i : Fin 2, ∑ j : Fin 2,
      (![1, 0] : Fin 2 → ℤ) i * gramA2 i j * (![1, 0] : Fin 2 → ℤ) j = 2) ∧
    (∃ U : Matrix (Fin 2) (Fin 2) ℤ,
      (U.det = 1 ∨ U.det = -1) ∧
      Uᵀ * gramA2 * U * gramA2 = (3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ∧
    (∀ p : ℕ, Nat.Prime p → p % 3 = 2 → ∀ a b : ℤ,
      (p : ℤ) ∣ (a ^ 2 - a * b + b ^ 2) →
        (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ^ 2 ∣ (a ^ 2 - a * b + b ^ 2)) :=
  ⟨gramA2_det_eq, gramA2_min_norm, by decide, gramA2_isodual, eisenstein_prime_two_mod_three⟩

end LHalf2Concrete

end
