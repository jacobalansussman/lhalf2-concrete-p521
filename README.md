# Concrete Classical and 40-Qubit Hybrid L_l[1/2, 2] Budgets for secp256k1, NIST P-384, and P-521: Self-Dual Lattices, Four Simulation Barriers, and Prime-Field Obstructions

Standalone Lean 4 formalization packaged for the Palomar Registry (`formalization.yaml` v0.4).

## Environment Pins
- **Lean toolchain:** `leanprover/lean4:v4.37.1`
- **Mathlib commit:** `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
- **Comparator config:** `comparator.json` (`Challenge` vs `LHalf2Concrete`)

## Headline Challenge Theorems (Zero Custom Definitions)
- `LHalf2Concrete.poisson_uncertainty_product_exact`
- `LHalf2Concrete.poisson_no_simultaneous_continuous_and_discrete`
- `LHalf2Concrete.degree_k_am_gm_lower_bound`
- `LHalf2Concrete.serre_tate_torsion_lift_zero_leak`
- `LHalf2Concrete.eisenstein_norm_mod_three_ne_two`
- `LHalf2Concrete.eisenstein_a2_self_dual_tau_sq`
- `LHalf2Concrete.prime_field_gaudry_exponent_ge_one`
- `LHalf2Concrete.prime_field_smoothness_floor_ge_two_thirds`
- `LHalf2Concrete.hurwitz_d4_gram_det_and_density`
- `LHalf2Concrete.bitcoin_tripwire_optout_security_collapse`

## Reproduction & Verification
```bash
lake exe cache get
bash scripts/verify.sh
```

All library modules compile with `-DautoImplicit=false -DwarningAsError=true`, zero `sorry`, zero custom axioms (strictly `[propext, Classical.choice, Quot.sound]` or empty), and pass fresh independent kernel replay via `lake env leanchecker --verbose --fresh Compare`. The only `sorry` occurrences live exclusively in `Challenge.lean` per the Palomar Comparator interface.

## License
Apache-2.0
