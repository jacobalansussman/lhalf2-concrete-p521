#!/usr/bin/env python3
"""
Experiment (Bitcoin secp256k1 Degree-16 Cyclotomic CRT Harvest): Real 256-Bit Bitcoin `secp256k1` Degree-16 (`F_{p^12}..F_{p^16}`)
Frobenius & Cyclotomic New-Torsion CRT Harvest!
======================================================================================
Extends the degree-6 exact factorization of REAL Bitcoin `secp256k1` from degree <= 6
(84.68 / 256 free CRT bits) through degree <= 12 and all the way to **degree <= 16**
(`#E(F_{p^k})` for k = 1..16)!

For Bitcoin's official curve:
    p = 2^256 - 2^32 - 977
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141  (prime!)
    t = p + 1 - n

The Frobenius eigenvalues alpha, bar(alpha) satisfy alpha + bar(alpha) = t and
alpha * bar(alpha) = p. Hence for EVERY extension degree k >= 1:
    t_0 = 2,   t_1 = t,   t_k = t * t_{k-1} - p * t_{k-2}
    #E(F_{p^k}) = p^k + 1 - t_k = prod_{d | k} C_d
where C_k = Phi_k(alpha) * Phi_k(bar(alpha)) is the EXACT positive integer norm of the
k-th cyclotomic polynomial evaluated at Frobenius (the exact new-torsion layer of degree k,
of bit-length ~ 256 * phi(k))!

Checks exact divisibility and coprimality `gcd(n, C_k) == 1` for every k = 2..16, factors
EVERY layer C_1 .. C_16 for all primes <= 500,000, and discovers:
  1. Exact new primes r === 1 (mod 3) (Eisenstein-split CRT moduli) AND all primes <= 5e5
     in each cyclotomic layer k = 1..16.
  2. Exact cumulative CRT bit-harvest at degree <= 6, 12, and the EXACT minimum degree D*
     where real Bitcoin `secp256k1` crosses `>= 256` full bits of smooth r === 1 (mod 3)
     auxiliary torsion!
  3. CRUCIAL HONEST DISTINCTION: `gcd(n, C_k) == 1` for all k >= 2 (so ZERO direct
     Pohlig-Hellman leak on Bitcoin's prime-order base point G!), YET the entire 256-bit
     auxiliary r-torsion CRT basis lives in tiny extensions `F_{p^k}` (k <= D*) instead
     of `F_{p^(r-1)}`!

Python 3.9+ stdlib only, deterministic, assertions enabled.
"""
import math


def sieve_primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(sieve) if v]


def mobius(n):
    if n == 1:
        return 1
    mu = 1
    d = 2
    temp = n
    while d * d <= temp:
        if temp % d == 0:
            temp //= d
            if temp % d == 0:
                return 0
            mu = -mu
        d += 1
    if temp > 1:
        mu = -mu
    return mu


def euler_phi(n):
    res = n
    d = 2
    temp = n
    while d * d <= temp:
        if temp % d == 0:
            while temp % d == 0:
                temp //= d
            res -= res // d
        d += 1
    if temp > 1:
        res -= res // temp
    return res


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def main():
    print("=" * 98)
    print("EXPERIMENT: REAL 256-BIT BITCOIN secp256k1 DEGREE-16 CYCLOTOMIC CRT HARVEST")
    print("=" * 98)

    p = (1 << 256) - (1 << 32) - 977
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    t = p + 1 - n

    K_MAX = 16
    T = [2, t]
    for k in range(2, K_MAX + 1):
        T.append(t * T[k - 1] - p * T[k - 2])

    E_ord = {k: (pow(p, k) + 1 - T[k]) for k in range(1, K_MAX + 1)}
    assert E_ord[1] == n
    assert E_ord[2] == (p + 1 - t) * (p + 1 + t)

    C = {}
    for k in range(1, K_MAX + 1):
        num = 1
        den = 1
        for d in divisors(k):
            mu = mobius(k // d)
            if mu == 1:
                num *= E_ord[d]
            elif mu == -1:
                den *= E_ord[d]
        assert num % den == 0, f"Cyclotomic Mobius division failed at k={k}!"
        C[k] = num // den

    for k in range(1, K_MAX + 1):
        prod_d = 1
        for d in divisors(k):
            prod_d *= C[d]
        assert prod_d == E_ord[k], f"Product identity failed at k={k}!"
        if k >= 2:
            assert math.gcd(n, C[k]) == 1

    assert C[4] == p * p + 1 + T[2]

    B_LIM = 500_000
    primes = sieve_primes(B_LIM)
    print(f"  Factoring exact cyclotomic norms C_1..C_{K_MAX} of real Bitcoin secp256k1 for all primes <= {B_LIM:,} ({len(primes):,} primes)...\n")

    seen_all = set()
    seen_1mod3 = set()
    cum_bits_all = 0.0
    cum_bits_1mod3 = 0.0
    first_256_deg = None

    print(f"  {'k':>2} | {'phi(k)':>6} | {'bits(C_k)':>9} | {'New r=1(3) primes <= 5e5':<36} | {'Layer b(1m3)':>12} | {'Cum b(1m3)':>10} | {'Cum b(ALL)':>10}")
    print("  " + "-" * 98)

    layer_stats = {}
    for k in range(1, K_MAX + 1):
        val = C[k]
        found = []
        for q in primes:
            if val % q == 0:
                found.append(q)
                while val % q == 0:
                    val //= q
        new_all = [q for q in found if q not in seen_all]
        new_1m3 = [q for q in found if (q % 3 == 1) and (q not in seen_1mod3)]
        for q in new_all:
            seen_all.add(q)
            cum_bits_all += math.log2(q)
        layer_b_1m3 = sum(math.log2(q) for q in new_1m3)
        for q in new_1m3:
            seen_1mod3.add(q)
            cum_bits_1mod3 += math.log2(q)
        if first_256_deg is None and cum_bits_1mod3 >= 256.0:
            first_256_deg = k
        layer_stats[k] = {
            "phi": euler_phi(k),
            "bits": C[k].bit_length(),
            "new_1m3": new_1m3,
            "new_all": new_all,
            "layer_b_1m3": layer_b_1m3,
            "cum_1m3": cum_bits_1mod3,
            "cum_all": cum_bits_all,
        }
        p_str = str(new_1m3) if len(str(new_1m3)) <= 36 else str(new_1m3[:4])[:-1] + ", ...]"
        print(f"  {k:2d} | {euler_phi(k):6d} | {C[k].bit_length():9d} | {p_str:<36} | {layer_b_1m3:12.2f} | {cum_bits_1mod3:10.2f} | {cum_bits_all:10.2f}")

    b_deg6_1m3 = layer_stats[6]["cum_1m3"]
    b_deg12_1m3 = layer_stats[12]["cum_1m3"]
    b_deg16_1m3 = layer_stats[K_MAX]["cum_1m3"]
    b_deg16_all = layer_stats[K_MAX]["cum_all"]
    assert sum(euler_phi(k) for k in range(1, 13)) == 46
    assert sum(euler_phi(k) for k in range(1, K_MAX + 1)) == 80

    print(f"\n  SUMMARY (REAL 256-BIT BITCOIN secp256k1 DEGREE <= {K_MAX} CYCLOTOMIC CRT HARVEST, primes <= 500,000):")
    print(f"    * Degree <= 6  CM-split (r === 1 mod 3) CRT harvest: {b_deg6_1m3:6.2f} / 256 bits")
    print(f"    * Degree <= 12 CM-split (r === 1 mod 3) CRT harvest: {b_deg12_1m3:6.2f} / 256 bits")
    print(f"    * Degree <= 16 CM-split (r === 1 mod 3) CRT harvest: {b_deg16_1m3:6.2f} / 256 bits  ({len(seen_1mod3)} distinct primes)")
    print(f"    * Degree <= 16 ALL-prime                CRT harvest: {b_deg16_all:6.2f} / 256 bits  ({len(seen_all)} distinct primes)")
    print(f"    * EXACT minimum degree crossing >= 256 bits of smooth r===1(3) auxiliary torsion: D* = {first_256_deg}!")
    print(f"    * CRUCIAL HONEST DISTINCTION: gcd(n, C_k) == 1 for ALL k = 2..16 (ZERO direct Pohlig-Hellman leak on")
    print(f"      Bitcoin's prime-order base point G!), YET the entire 256-bit auxiliary r-torsion CRT basis for")
    print(f"      L[1/2, 2] lives inside tiny extensions F_{{p^k}} (k <= {first_256_deg}, Karatsuba ~{first_256_deg**1.585:.1f}x) instead of F_{{p^(r-1)}}!")

    assert b_deg6_1m3 > 80.0
    assert b_deg12_1m3 > 220.0
    assert first_256_deg is not None and first_256_deg <= 16
    assert b_deg16_1m3 >= 256.0
    print("\nALL REAL BITCOIN F_{p^16} CYCLOTOMIC CRT HARVEST ASSERTIONS PASSED!")


if __name__ == "__main__":
    main()
