module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hurwitz `D_4` Cartan Lattice: Determinant, Shortest Vector, and `GL_4(ℤ)` Isoduality

Defines the `4 × 4` Cartan Gram matrix `gramD4` of the Hurwitz `D_4` lattice and proves:
1. `gramD4.det = 4`.
2. Sharp shortest-vector bound `λ₁²(D_4) = 2`, attained at `![1, 0, 0, 0]`.
3. Exact `GL_4(ℤ)` scaled self-duality (`D_4^* ≅ (1/√2) D_4`) via the unimodular integer witness
   `V = !![1, 2, 1, 1; 2, 2, 1, 1; 1, 1, 0, 1; 1, 1, 1, 1]` with `V.det = 1` and
   `Vᵀ * gramD4 * V * gramD4 = 2 • I₄`.
-/

@[expose] public section

open scoped Matrix

namespace LHalf2Concrete

/-- The `4 × 4` Cartan Gram matrix of the Hurwitz `D_4` lattice. -/
def gramD4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2]

private lemma gramD4_det_eq : gramD4.det = 4 := by
  decide

private lemma gramD4_quad_expand (v : Fin 4 → ℤ) :
    ∑ i : Fin 4, ∑ j : Fin 4, v i * gramD4 i j * v j =
      2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 -
        v 0 * v 1 - v 1 * v 2 - v 1 * v 3) := by
  simp [gramD4, Fin.sum_univ_four]
  ring

private lemma gramD4_min_norm (v : Fin 4 → ℤ) (hv : v ≠ 0) :
    2 ≤ ∑ i : Fin 4, ∑ j : Fin 4, v i * gramD4 i j * v j := by
  rw [gramD4_quad_expand]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    funext i
    fin_cases i <;> simp [h]
  have hsum :
      4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - v 0 * v 1 - v 1 * v 2 - v 1 * v 3) =
        (2 * v 0 - v 1) ^ 2 + (2 * v 2 - v 1) ^ 2 + (2 * v 3 - v 1) ^ 2 + v 1 ^ 2 := by
    ring
  have hpos :
      0 < (2 * v 0 - v 1) ^ 2 + (2 * v 2 - v 1) ^ 2 + (2 * v 3 - v 1) ^ 2 + v 1 ^ 2 := by
    by_cases hv1 : v 1 = 0
    · rw [hv1]
      rcases hne with h0 | h1 | h2 | h3
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (2 * v 2), sq_nonneg (2 * v 3)]
      · exact absurd hv1 h1
      · nlinarith [sq_nonneg (2 * v 0), sq_pos_of_ne_zero h2, sq_nonneg (2 * v 3)]
      · nlinarith [sq_nonneg (2 * v 0), sq_nonneg (2 * v 2), sq_pos_of_ne_zero h3]
    · nlinarith [sq_nonneg (2 * v 0 - v 1), sq_nonneg (2 * v 2 - v 1),
        sq_nonneg (2 * v 3 - v 1), sq_pos_of_ne_zero hv1]
  omega

private lemma gramD4_isodual :
    ∃ V : Matrix (Fin 4) (Fin 4) ℤ,
      (V.det = 1 ∨ V.det = -1) ∧
      Vᵀ * gramD4 * V * gramD4 = (2 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  refine ⟨!![1, 2, 1, 1; 2, 2, 1, 1; 1, 1, 0, 1; 1, 1, 1, 1], Or.inl (by decide), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- **Theorem 3 (Hurwitz `D_4` Cartan Lattice: Determinant, Shortest Vector, and `GL_4(ℤ)` Isoduality):**
Proves `det(gramD4) = 4`, shortest nonzero norm `λ₁² = 2` attained at `![1, 0, 0, 0]`, and exact
`GL_4(ℤ)` scaled self-duality `Vᵀ * gramD4 * V * gramD4 = 2 • I₄`. -/
theorem d4_hurwitz_isodual_and_min_norm :
    gramD4.det = 4 ∧
    (∀ v : Fin 4 → ℤ, v ≠ 0 →
      2 ≤ ∑ i : Fin 4, ∑ j : Fin 4, v i * gramD4 i j * v j) ∧
    (∑ i : Fin 4, ∑ j : Fin 4,
      (![1, 0, 0, 0] : Fin 4 → ℤ) i * gramD4 i j * (![1, 0, 0, 0] : Fin 4 → ℤ) j = 2) ∧
    (∃ V : Matrix (Fin 4) (Fin 4) ℤ,
      (V.det = 1 ∨ V.det = -1) ∧
      Vᵀ * gramD4 * V * gramD4 = (2 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) :=
  ⟨gramD4_det_eq, gramD4_min_norm, by decide, gramD4_isodual⟩

end LHalf2Concrete

end
