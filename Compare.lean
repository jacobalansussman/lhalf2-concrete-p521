module

public import LHalf2Concrete

/-!
# Kernel Dependency Audit & Fresh Replay Entry Point — `Compare`

Audits kernel dependencies (`#print axioms`) for all six headline theorems and serves as the
root entry point for independent kernel replay via `lake env leanchecker --verbose --fresh Compare`.
Structural `Expr` equality between `Challenge` and `LHalf2Concrete` is verified separately by
`scripts/verify.sh` and the Palomar Comparator (`comparator.json`).
-/

@[expose] public section

#print axioms LHalf2Concrete.lhalf2_saddle_point_optimality
#print axioms LHalf2Concrete.a2_eisenstein_isodual_min_norm_and_primes
#print axioms LHalf2Concrete.d4_hurwitz_isodual_and_min_norm
#print axioms LHalf2Concrete.wht_parseval_and_uncertainty_principle
#print axioms LHalf2Concrete.sign_problem_exponential_variance_blowup
#print axioms LHalf2Concrete.coprime_torsion_direct_sum_splitting

end
