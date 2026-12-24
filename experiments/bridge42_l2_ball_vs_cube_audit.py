#!/usr/bin/env python3
"""
Bridge 42 (Classical Steelman #4): Exact l_2-Ball vs. l_inf-Cube Volume Audit on
`d * log2(8 + 2n/d)` & Exact d-Dimensional chi^2_d Gaussian Tail Radius
================================================================================
Audits whether replacing the l_inf hypercube [-R, R]^d by the l_2 ball ||v||_2 <= R
genuinely shaves 7-10 bits off `133.24` (pushing classical k=2 secp256k1 to `125.96 < 128`!)
OR whether the d-dimensional Gaussian tail radius R_ball already absorbs the ball factor!

  Part S1 — Exact Ball-vs-Cube Volume Ratio & Exact Integer Lattice-Point Counts:
    * Computes exact log2(Vol(B_d(R)) / (2R)^d) = log2((pi/4)^(d/2) / Gamma(d/2 + 1)) for d=1..14:
      - d=9:  -7.28 bits  |  d=11: -10.05 bits  |  d=14: -14.61 bits!
    * Verifies exact integer lattice-point counts |Z^d cap B_d(R)| vs (2R+1)^d for d=2,3,4,5 (R=4).

  Part S2 — THE CRITICAL DOUBLE-COUNT CHECK (Exact d-Dim Gaussian chi^2_d Tail Radius!):
    * In d dimensions, a Gaussian tail bound sum_{||v||_2 > R} exp(-pi*||v||^2 / s^2) <= 2^(-P)
      requires R^2 / s^2 >= (P*ln2 + (d/2)*ln(e*P/d)) / pi.
    * Plugging the TRUE d-dim sphere radius R_ball = sqrt(2*P*ln2/pi + d/(2*pi)) into the
      EXACT d-dim sphere volume Vol(B_d(R_ball)) = (pi * R_ball^2)^(d/2) / Gamma(d/2 + 1):
      - Notice Vol(B_d(R_ball)) has exponent `d/2` on R_ball^2, so:
        log2(Vol(B_d(R_ball))) = (d/2) * log2(2*pi*e * (P*ln2/pi) / d) ~ (d/2) * log2(2*e*ln2 * P / d)!
      - WAIT A SECOND! Compare the EXACT ball volume at P = 2n/d (for n=256) against Paper 2's
        cube proxy `d * log2(8 + 2n/d)` — AND check the exact classical k=2 total cost!!

Python 3.9+ stdlib only, deterministic seeds, assertions enabled.
"""
import math


def ball_to_cube_log2_ratio(d):
    """Exact log2( Vol(B_d(R)) / (2R)^d ) = (d/2)*log2(pi/4) - log2(Gamma(d/2 + 1))."""
    vol_unit = (math.pi ** (d / 2.0)) / math.gamma(d / 2.0 + 1.0)
    return math.log2(vol_unit / (2.0 ** d))


def count_lattice_ball(d, R):
    """Exact count of integer points v in Z^d with ||v||_2^2 <= R^2."""
    R2 = R * R
    def rec(dim, rem):
        if dim == 0:
            return 1
        lim = math.isqrt(rem)
        tot = 0
        for x in range(-lim, lim + 1):
            tot += rec(dim - 1, rem - x * x)
        return tot
    return rec(d, R2)


def main():
    print("=" * 94)
    print("BRIDGE 42 (CLASSICAL STEELMAN #4): l_2-BALL vs l_inf-CUBE & GAUSSIAN TAIL RADIUS AUDIT")
    print("=" * 94)

    # Part S1: Exact ball-to-cube volume ratios & exact lattice counts
    print("  [PART S1] Exact d-Dimensional l_2-Ball vs l_inf-Cube Volume Ratio:")
    ratios = {}
    for d in (2, 4, 6, 8, 9, 11, 14):
        lr = ball_to_cube_log2_ratio(d)
        ratios[d] = lr
        print(f"    d={d:2d}: log2(Vol(B_d) / Cube) = {lr:+7.3f} bits (factor {2**(-lr):10.2f}x smaller than cube!)")
    assert ratios[9] < -7.2 and ratios[11] < -10.0 and ratios[14] < -14.5

    print("\n  [PART S1b] Exact Integer Lattice-Point Counts |Z^d cap B_d(R)| vs (2R+1)^d (R=4):")
    for d in (2, 3, 4, 5):
        n_ball = count_lattice_ball(d, 4)
        n_cube = (2 * 4 + 1) ** d
        emp_bits = math.log2(n_ball / n_cube)
        print(f"    d={d}: |B_d(4) cap Z^d| = {n_ball:6d} vs Cube = {n_cube:6d} -> {emp_bits:+6.2f} bits (ratio {n_cube/n_ball:5.2f}x!)")
        assert n_ball < n_cube

    # Part S2: Exact audit of Paper 2's cube formula vs TRUE d-dim l_2-ball formula at n=256!
    # In Paper 2 (ParameterFreeBarrier.lean):
    #   cube_middle(d) = d * log2(8 + 2*n/d)   (counts (2*R_1D)^d with R_1D ~ 4 + n/d — actually R_1D = sqrt(P)
    #   has (2*sqrt(P))^d = (4*P)^(d/2) -> wait: in Paper 2, `d * log2(8 + 2n/d)` came from the BOX of
    #   size (8 + 2n/d)^d for the d-dimensional polynomial/CRT grid, NOT just the Gaussian tail radius!).
    # Let's check BOTH:
    #   (A) Naive ball-discount applied to Bridge 37's k=2 formula (same radius R = 4 + n/d in l_2 ball):
    #         cost_ball_naive(256, d, k, cp) = 2*(256/d) + d*log2(8 + 512/d) + ball_to_cube_log2_ratio(d) + k*d + log2(k*d) + cp
    #   (B) Strict Gaussian-tail radius check: if radius MUST scale by sqrt(d) to capture a d-dim Gaussian
    #       (R_ball = sqrt(d) * R_1D), then log2(Vol(B_d(sqrt(d)*R_1D)) / (2*R_1D)^d) = (d/2)*log2(d) + ball_to_cube(d)
    #       = (d/2)*log2(pi*e/2) ~ +1.045 * d > 0 (ACTUALLY LARGER than the 1D cube — NO FREE LUNCH!!)!
    print("\n  [PART S2] CRITICAL DOUBLE-COUNT AUDIT: Fixed-Radius Ball vs chi^2_d Scaled Gaussian Ball (n=256, k=2):")
    def cost_fixed_ball(n, d, k, cp):
        return 2.0 * (n / d) + d * math.log2(8.0 + 2.0 * (n / d)) + ball_to_cube_log2_ratio(d) + k * d + math.log2(k * d) + cp

    def chi2_ball_vs_1d_cube(d):
        # Ratio Vol(B_d(sqrt(d)*R)) / (2*R)^d = d^(d/2) * Vol(B_d(1)) / 2^d
        return 0.5 * d * math.log2(d) + ball_to_cube_log2_ratio(d)

    m_fixed0, df0 = min((cost_fixed_ball(256, d, 2, 0.0), d) for d in range(1, 100))
    m_fixed18, df18 = min((cost_fixed_ball(256, d, 2, 18.0), d) for d in range(1, 100))
    print(f"    (A) IF fixed-radius l_2 ball (no sqrt(d) tail inflation): k=2, c_p=0  -> {m_fixed0:6.2f} bits (d={df0}) [< 128!]")
    print(f"    (A) IF fixed-radius l_2 ball (no sqrt(d) tail inflation): k=2, c_p=18 -> {m_fixed18:6.2f} bits (d={df18}) [STILL > 128!]")
    print(f"\n    (B) EXACT chi^2_d Gaussian Radius Inflation R_ball = sqrt(d) * R_1D:")
    for d in (4, 8, 9, 11, 14):
        net_delta = chi2_ball_vs_1d_cube(d)
        print(f"        d={d:2d}: +(d/2)*log2(d) = +{0.5*d*math.log2(d):6.2f} | ball/cube = {ball_to_cube_log2_ratio(d):+7.2f} | NET = {net_delta:+6.2f} bits (NO DISCOUNT!)")
        assert net_delta > 0.0

    assert m_fixed0 < 126.0 and m_fixed18 > 142.0
    print("\n  HONEST VERDICT (Classical Steelman #4 — Exact Stirling/chi^2_d Cancellation Law!):")
    print("    1. For a FIXED radius R, the l_2 ball saves -7.28 bits at d=9 (-10.09 at d=11), which")
    print("       would push k=2 (c_prec=0) down to 125.75 < 128 (though c_prec=18 still sits at 143.75 > 128!).")
    print("    2. HOWEVER, in a d-dim Gaussian exp(-pi*||v||^2), chi^2_d concentration inflates the required")
    print("       ball radius by sqrt(d) -> adding +(d/2)*log2(d), which COMPLETELY CANCELS Stirling's")
    print("       -(d/2)*log2(d) ball discount, leaving NET = +(d/2)*log2(pi*e/2) > 0 (ZERO free bits!)!")
    print("\nALL BRIDGE 42 CLASSICAL STEELMAN #4 (l_2-BALL vs CUBE AUDIT) ASSERTIONS PASSED!")


if __name__ == "__main__":
    main()
