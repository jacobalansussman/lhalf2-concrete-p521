module

public import LHalf2Concrete.LHalf2PrecisionFloor
public import LHalf2Concrete.PfaffianDiffusionBarrier
public import LHalf2Concrete.WHTEntanglementBarrier
public import LHalf2Concrete.StabilizerMagicBarrier
public import LHalf2Concrete.HybridQuantumLHalf2
public import LHalf2Concrete.SignProblemMCBarrier
public import LHalf2Concrete.ConcreteSecp256k1Budget
public import LHalf2Concrete.BitcoinFp12CRTHarvest
public import LHalf2Concrete.CubicMetaplecticBarrier
public import LHalf2Concrete.SerreTatePadicAndAGPWidth
public import LHalf2Concrete.EisensteinShellSparsity
public import LHalf2Concrete.PadeTightContinuation
public import LHalf2Concrete.IsogenyGraphSmoothness
public import LHalf2Concrete.HigherGenusWeilDescent
public import LHalf2Concrete.ConcreteSecp256k1Benchmark
public import LHalf2Concrete.BitcoinP521AndTensorRank

@[expose] public section

namespace LHalf2Concrete


theorem poisson_uncertainty_product_exact
    (π₀ σ : ℝ) (hσ : σ ≠ 0) :
    (π₀ * σ ^ 2) * (π₀ / σ ^ 2) = π₀ ^ 2 :=
  PQCATG.PfaffianDiffusionBarrier.poisson_uncertainty_product_exact π₀ σ hσ

theorem poisson_no_simultaneous_continuous_and_discrete
    (π₀ σ : ℝ) (hπ : 0 < π₀) (hσ : 0 < σ) :
    ¬ (π₀ * σ ^ 2 < π₀ ∧ π₀ / σ ^ 2 < π₀) :=
  PQCATG.PfaffianDiffusionBarrier.poisson_no_simultaneous_continuous_and_discrete π₀ σ hπ hσ

theorem degree_k_am_gm_lower_bound (n d k β : ℚ) (hd : d ≠ 0) :
    (k * (n / d) + β * d) ^ 2 ≥ 4 * k * β * n :=
  PQCATG.CubicMetaplecticBarrier.degree_k_am_gm_lower_bound n d k β hd

theorem serre_tate_torsion_lift_zero_leak {G R : Type*} [CommRing G]
    (L : G → R) (P_can ε ℓ k : G) (htor : ℓ * P_can = 0) :
    L (ℓ * (k * P_can + ε)) = L (ℓ * ε) :=
  PQCATG.SerreTatePadicAndAGPWidth.serre_tate_torsion_lift_zero_leak L P_can ε ℓ k htor

theorem eisenstein_norm_mod_three_ne_two (a b : ℤ) :
    (a ^ 2 - a * b + b ^ 2) % 3 ≠ 2 :=
  PQCATG.EisensteinShellSparsity.eisenstein_norm_mod_three_ne_two a b

theorem eisenstein_a2_self_dual_tau_sq (τ : ℚ) (hτ : τ ≠ 0) (hfix : τ = 4 / (3 * τ)) :
    3 * τ ^ 2 = 4 :=
  PQCATG.PadeTightContinuation.eisenstein_a2_self_dual_tau_sq τ hτ hfix

theorem prime_field_gaudry_exponent_ge_one (g : ℚ) (hg : 2 ≤ g) :
    (1 : ℚ) ≤ 2 - 2 / g ∧ (1 : ℚ) / 2 < 2 - 2 / g :=
  PQCATG.HigherGenusWeilDescent.prime_field_gaudry_exponent_ge_one g hg

theorem prime_field_smoothness_floor_ge_two_thirds (g : ℚ) (hg : 2 ≤ g) :
    (2 : ℚ) / 3 ≤ g / (g + 1) ∧ (1 : ℚ) / 2 < g / (g + 1) :=
  PQCATG.HigherGenusWeilDescent.prime_field_smoothness_floor_ge_two_thirds g hg

theorem hurwitz_d4_gram_det_and_density :
    (2 * (2 * (2 * 2 - 0 * 0) - (-1) * ((-1) * 2 - 0 * (-1)) + (-1) * ((-1) * 0 - 2 * (-1))) -
     (-1) * ((-1) * (2 * 2 - 0 * 0) - (-1) * (0 * 2 - 0 * 0) + (-1) * (0 * 0 - 2 * 0)) : ℤ) = 4 ∧
    (4 : ℚ) / 16 = (1 / 2 : ℚ) ^ 2 ∧
    (1 / 2 : ℚ) < 1 ∧
    2 * (1 / 2 : ℚ) = 1 :=
  PQCATG.BitcoinP521AndTensorRank.hurwitz_d4_gram_det_and_density

theorem bitcoin_tripwire_optout_security_collapse
    (sec_disabled sec_p521 sec_rho : ℕ)
    (hdis : sec_p521 ≤ sec_disabled)
    (hdeg : sec_p521 < sec_rho) :
    min sec_disabled (max 0 sec_p521) = sec_p521 ∧
    min sec_disabled (max 0 sec_p521) < sec_rho :=
  PQCATG.BitcoinP521AndTensorRank.bitcoin_tripwire_optout_security_collapse sec_disabled sec_p521 sec_rho hdis hdeg

end LHalf2Concrete

end
