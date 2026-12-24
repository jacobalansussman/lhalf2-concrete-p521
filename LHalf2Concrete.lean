module

public import LHalf2Concrete.SaddlePointOptimality
public import LHalf2Concrete.EisensteinA2Isodual
public import LHalf2Concrete.HurwitzD4Isodual
public import LHalf2Concrete.WHTParsevalUncertainty
public import LHalf2Concrete.SignProblemVarianceBlowup
public import LHalf2Concrete.CoprimeTorsionSplitting

/-!
# Root Module — `LHalf2Concrete`

Re-exports the six headline Challenge theorems (`LHalf2Concrete.lhalf2_saddle_point_optimality`,
`LHalf2Concrete.a2_eisenstein_isodual_min_norm_and_primes`,
`LHalf2Concrete.d4_hurwitz_isodual_and_min_norm`,
`LHalf2Concrete.wht_parseval_and_uncertainty_principle`,
`LHalf2Concrete.sign_problem_exponential_variance_blowup`, and
`LHalf2Concrete.coprime_torsion_direct_sum_splitting`) and the three transparent helper
definitions (`LHalf2Concrete.gramA2`, `LHalf2Concrete.gramD4`, `LHalf2Concrete.wht`).
-/

@[expose] public section

end
