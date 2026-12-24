module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Serre–Tate Coprime Torsion Direct-Sum Splitting & Canonical-Lift Error Orthogonality

Proves that in ANY additive commutative group `A`, for ANY coprime natural numbers `ℓ, q : ℕ`
and ANY `(ℓ * q)`-torsion element `x : A` (`(ℓ * q) • x = 0`):
1. `x` decomposes uniquely as `x = p.1 + p.2` with `ℓ • p.1 = 0` and `q • p.2 = 0`.
2. For that unique decomposition, `ℓ • x = ℓ • p.2` — strictly independent of the `ℓ`-torsion
   component `p.1` (generalizing the canonical-lift zero-leakage obstruction).
-/

@[expose] public section

namespace LHalf2Concrete

/-- **Theorem 6 (Exact Serre–Tate Coprime Torsion Direct-Sum Splitting & Error Orthogonality):**
In any additive commutative group `A`, if `Nat.Coprime ℓ q` and `(ℓ * q) • x = 0`, then there
exists a unique pair `p : A × A` with `x = p.1 + p.2`, `ℓ • p.1 = 0`, and `q • p.2 = 0`,
and moreover `ℓ • x = ℓ • p.2` (strictly independent of the `ℓ`-torsion component `p.1`). -/
theorem coprime_torsion_direct_sum_splitting
    {A : Type*} [AddCommGroup A] (ℓ q : ℕ) (hcop : Nat.Coprime ℓ q)
    (x : A) (hx : (ℓ * q) • x = 0) :
    (∃! p : A × A, x = p.1 + p.2 ∧ ℓ • p.1 = 0 ∧ q • p.2 = 0) ∧
    (∀ p : A × A, x = p.1 + p.2 → ℓ • p.1 = 0 → q • p.2 = 0 → ℓ • x = ℓ • p.2) := by
  have hbez : (1 : ℤ) = (ℓ : ℤ) * Nat.gcdA ℓ q + (q : ℤ) * Nat.gcdB ℓ q := by
    have h := Nat.gcd_eq_gcd_ab ℓ q
    rw [hcop.gcd_eq_one] at h
    simpa using h
  set a : ℤ := Nat.gcdA ℓ q
  set b : ℤ := Nat.gcdB ℓ q
  have hx_z : ((ℓ : ℤ) * (q : ℤ)) • x = 0 := by
    have hcast : ((ℓ * q : ℕ) : ℤ) • x = (ℓ * q) • x := natCast_zsmul x (ℓ * q)
    simpa [Nat.cast_mul] using hcast.trans hx
  constructor
  · refine ⟨(((q : ℤ) * b) • x, ((ℓ : ℤ) * a) • x), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [← add_zsmul, add_comm ((q : ℤ) * b), ← hbez, one_zsmul]
      · rw [← natCast_zsmul, ← mul_zsmul,
          show (ℓ : ℤ) * ((q : ℤ) * b) = b * ((ℓ : ℤ) * (q : ℤ)) by ring,
          mul_zsmul, hx_z, zsmul_zero]
      · rw [← natCast_zsmul, ← mul_zsmul,
          show (q : ℤ) * ((ℓ : ℤ) * a) = a * ((ℓ : ℤ) * (q : ℤ)) by ring,
          mul_zsmul, hx_z, zsmul_zero]
    · rintro ⟨p1, p2⟩ ⟨hsum, hℓ1, hq2⟩
      have hℓ1_z : (ℓ : ℤ) • p1 = 0 := by rw [natCast_zsmul, hℓ1]
      have hq2_z : (q : ℤ) • p2 = 0 := by rw [natCast_zsmul, hq2]
      have hp1 : p1 = ((q : ℤ) * b) • x := by
        have h1 : ((q : ℤ) * b) • x = ((q : ℤ) * b) • p1 + ((q : ℤ) * b) • p2 := by
          rw [hsum, zsmul_add]
        have h2 : ((q : ℤ) * b) • p2 = 0 := by
          rw [mul_comm, mul_zsmul, hq2_z, zsmul_zero]
        have h3 : ((ℓ : ℤ) * a) • p1 = 0 := by
          rw [mul_comm, mul_zsmul, hℓ1_z, zsmul_zero]
        have h4 : ((q : ℤ) * b) • p1 = p1 := by
          have hqb : (q : ℤ) * b = 1 - (ℓ : ℤ) * a := by linarith
          rw [hqb, sub_zsmul, one_zsmul, h3, neg_zero, add_zero]
        rw [h1, h2, add_zero, h4]
      have hp2 : p2 = ((ℓ : ℤ) * a) • x := by
        have h1 : ((ℓ : ℤ) * a) • x = ((ℓ : ℤ) * a) • p1 + ((ℓ : ℤ) * a) • p2 := by
          rw [hsum, zsmul_add]
        have h2 : ((ℓ : ℤ) * a) • p1 = 0 := by
          rw [mul_comm, mul_zsmul, hℓ1_z, zsmul_zero]
        have h3 : ((q : ℤ) * b) • p2 = 0 := by
          rw [mul_comm, mul_zsmul, hq2_z, zsmul_zero]
        have h4 : ((ℓ : ℤ) * a) • p2 = p2 := by
          have hℓa : (ℓ : ℤ) * a = 1 - (q : ℤ) * b := by linarith
          rw [hℓa, sub_zsmul, one_zsmul, h3, neg_zero, add_zero]
        rw [h1, h2, zero_add, h4]
      exact Prod.ext hp1 hp2
  · intro p hsum hℓ1 _hq2
    rw [hsum, nsmul_add, hℓ1, zero_add]

end LHalf2Concrete

end
