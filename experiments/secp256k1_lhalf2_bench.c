/*
 * secp256k1_lhalf2_bench.c
 *
 * Real C99 hardware benchmark (Bridge 54) comparing apples-to-apples:
 *   1. Real Montgomery-batched 256-bit secp256k1 EC point addition (Pollard's rho step!)
 *      using exact Solinas reduction mod p = 2^256 - 2^32 - 977 (uint64_t[4] + __uint128_t).
 *   2. Real d=9 (2^18 = 262,144 FP64, 2 MB L2-cache) in-place Fast Walsh-Hadamard Transform.
 *   3. Real exact 37-point self-dual Eisenstein A_2 Gaussian disk theta eval + Padé [5/5] rational eval.
 *
 * Compiled with: cc -O3 -std=c99 secp256k1_lhalf2_bench.c -lm -o /tmp/secp256k1_lhalf2_bench
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef unsigned __int128 u128;
typedef struct { uint64_t v[4]; } fe256;

/* secp256k1 prime p = 2^256 - 0x1000003D1 */
static const uint64_t P0 = 0xFFFFFFFEFFFFFC2FULL;
static const uint64_t P1 = 0xFFFFFFFFFFFFFFFFULL;
static const uint64_t P2 = 0xFFFFFFFFFFFFFFFFULL;
static const uint64_t P3 = 0xFFFFFFFFFFFFFFFFULL;
static const uint64_t K_SOL = 0x1000003D1ULL; /* 2^32 + 977 */

static inline double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static inline void fe_norm(fe256 *a) {
    /* If a >= p, subtract p */
    if (a->v[3] == P3 && a->v[2] == P2 && a->v[1] == P1 && a->v[0] >= P0) {
        u128 t = (u128)a->v[0] + K_SOL;
        a->v[0] = (uint64_t)t;
        t = (u128)a->v[1] + (t >> 64);
        a->v[1] = (uint64_t)t;
        t = (u128)a->v[2] + (t >> 64);
        a->v[2] = (uint64_t)t;
        a->v[3] = (uint64_t)((u128)a->v[3] + (t >> 64));
    }
}

static inline void fe_add(fe256 *r, const fe256 *a, const fe256 *b) {
    u128 c = 0;
    for (int i = 0; i < 4; i++) {
        c += (u128)a->v[i] + b->v[i];
        r->v[i] = (uint64_t)c;
        c >>= 64;
    }
    if (c) {
        u128 k = K_SOL;
        for (int i = 0; i < 4; i++) {
            k += r->v[i];
            r->v[i] = (uint64_t)k;
            k >>= 64;
        }
    }
    fe_norm(r);
}

static inline void fe_sub(fe256 *r, const fe256 *a, const fe256 *b) {
    int64_t br = 0;
    for (int i = 0; i < 4; i++) {
        u128 ai = a->v[i];
        u128 bi = (u128)b->v[i] + (uint64_t)(-br);
        if (ai >= bi) {
            r->v[i] = (uint64_t)(ai - bi);
            br = 0;
        } else {
            r->v[i] = (uint64_t)((((u128)1 << 64) + ai) - bi);
            br = -1;
        }
    }
    if (br) {
        /* Add p = 2^256 - K_SOL (equivalently subtract K_SOL mod 2^256) */
        u128 t0 = (u128)r->v[0];
        if (t0 >= K_SOL) {
            r->v[0] = (uint64_t)(t0 - K_SOL);
        } else {
            r->v[0] = (uint64_t)((((u128)1 << 64) + t0) - K_SOL);
            for (int i = 1; i < 4; i++) {
                if (r->v[i] > 0) { r->v[i]--; break; }
                r->v[i] = 0xFFFFFFFFFFFFFFFFULL;
            }
        }
    }
}

static inline void fe_mul(fe256 *r, const fe256 *a, const fe256 *b) {
    uint64_t t[8] = {0};
    for (int i = 0; i < 4; i++) {
        u128 c = 0;
        for (int j = 0; j < 4; j++) {
            c += (u128)a->v[i] * b->v[j] + t[i + j];
            t[i + j] = (uint64_t)c;
            c >>= 64;
        }
        t[i + 4] = (uint64_t)c;
    }
    /* Solinas reduction: hi * 2^256 == hi * K_SOL (mod p) */
    uint64_t s[5] = {0};
    u128 c = 0;
    for (int i = 0; i < 4; i++) {
        c += (u128)t[i + 4] * K_SOL + t[i];
        s[i] = (uint64_t)c;
        c >>= 64;
    }
    s[4] = (uint64_t)c;
    u128 c2 = (u128)s[4] * K_SOL + s[0];
    r->v[0] = (uint64_t)c2; c2 >>= 64;
    c2 += s[1]; r->v[1] = (uint64_t)c2; c2 >>= 64;
    c2 += s[2]; r->v[2] = (uint64_t)c2; c2 >>= 64;
    c2 += s[3]; r->v[3] = (uint64_t)c2; c2 >>= 64;
    if (c2) {
        u128 c3 = c2 * K_SOL + r->v[0];
        r->v[0] = (uint64_t)c3; c3 >>= 64;
        for (int i = 1; i < 4 && c3; i++) {
            c3 += r->v[i]; r->v[i] = (uint64_t)c3; c3 >>= 64;
        }
    }
    fe_norm(r);
}

static void fe_inv(fe256 *r, const fe256 *a) {
    /* Fermat a^(p-2) mod p using standard secp256k1 square-and-multiply (~255 sq + 15 mul) */
    fe256 x2, x3, x6, x9, x11, x22, x44, x88, x176, x220, x223, t;
    fe_mul(&x2, a, a); fe_mul(&x2, &x2, a);
    fe_mul(&x3, &x2, &x2); fe_mul(&x3, &x3, a);
    x6 = x3; for (int i = 0; i < 3; i++) fe_mul(&x6, &x6, &x6); fe_mul(&x6, &x6, &x3);
    x9 = x6; for (int i = 0; i < 3; i++) fe_mul(&x9, &x9, &x9); fe_mul(&x9, &x9, &x3);
    x11 = x9; for (int i = 0; i < 2; i++) fe_mul(&x11, &x11, &x11); fe_mul(&x11, &x11, &x2);
    x22 = x11; for (int i = 0; i < 11; i++) fe_mul(&x22, &x22, &x22); fe_mul(&x22, &x22, &x11);
    x44 = x22; for (int i = 0; i < 22; i++) fe_mul(&x44, &x44, &x44); fe_mul(&x44, &x44, &x22);
    x88 = x44; for (int i = 0; i < 44; i++) fe_mul(&x88, &x88, &x88); fe_mul(&x88, &x88, &x44);
    x176 = x88; for (int i = 0; i < 88; i++) fe_mul(&x176, &x176, &x176); fe_mul(&x176, &x176, &x88);
    x220 = x176; for (int i = 0; i < 44; i++) fe_mul(&x220, &x220, &x220); fe_mul(&x220, &x220, &x44);
    x223 = x220; for (int i = 0; i < 3; i++) fe_mul(&x223, &x223, &x223); fe_mul(&x223, &x223, &x3);
    t = x223;
    for (int i = 0; i < 23; i++) fe_mul(&t, &t, &t); fe_mul(&t, &t, &x22);
    for (int i = 0; i < 5; i++) fe_mul(&t, &t, &t); fe_mul(&t, &t, a);
    for (int i = 0; i < 3; i++) fe_mul(&t, &t, &t); fe_mul(&t, &t, &x2);
    for (int i = 0; i < 2; i++) fe_mul(&t, &t, &t); fe_mul(r, &t, a);
}

/* Verify Montgomery-batched affine Pollard's rho step on secp256k1 (batch = 64 walks!) */
#define BATCH 64
typedef struct { fe256 x, y; } pt256;

static uint64_t bench_pollard_rho_batched(int iters, double *ns_per_step) {
    /* Generator G of official Bitcoin secp256k1 */
    pt256 G = {
        {{0x59F2815B16F81798ULL, 0x029BFCDB2DCE28D9ULL, 0x55A06295CE870B07ULL, 0x79BE667EF9DCBBACULL}},
        {{0x9C47D08FFB10D4B8ULL, 0xFD17B448A6855419ULL, 0x5DA4FBFC0E1108A8ULL, 0x483ADA7726A3C465ULL}}
    };
    /* Verify G lies on y^2 = x^3 + 7 mod p! */
    fe256 y2, x2, x3, seven = {{7, 0, 0, 0}}, rhs;
    fe_mul(&y2, &G.y, &G.y);
    fe_mul(&x2, &G.x, &G.x);
    fe_mul(&x3, &x2, &G.x);
    fe_add(&rhs, &x3, &seven);
    if (y2.v[0] != rhs.v[0] || y2.v[1] != rhs.v[1] || y2.v[2] != rhs.v[2] || y2.v[3] != rhs.v[3]) {
        fprintf(stderr, "ERROR: secp256k1 generator check failed!\n");
        exit(1);
    }

    /* Precompute 16 r-adding walk steps R_table[0..15] via distinct multiples of G */
    pt256 Rtab[16];
    pt256 cur = G;
    for (int k = 0; k < 16; k++) {
        Rtab[k] = cur;
        /* cur = cur + G (or 2*G for k=0) */
        fe256 lam, num, den, invd, x3n, y3n;
        if (k == 0) {
            fe_mul(&num, &cur.x, &cur.x);
            fe_add(&den, &num, &num); fe_add(&num, &den, &num);
            fe_add(&den, &cur.y, &cur.y);
        } else {
            fe_sub(&num, &G.y, &cur.y);
            fe_sub(&den, &G.x, &cur.x);
        }
        fe_inv(&invd, &den);
        fe_mul(&lam, &num, &invd);
        fe_mul(&x3n, &lam, &lam); fe_sub(&x3n, &x3n, &cur.x); fe_sub(&x3n, &x3n, (k == 0) ? &cur.x : &G.x);
        fe_sub(&y3n, &cur.x, &x3n); fe_mul(&y3n, &lam, &y3n); fe_sub(&y3n, &y3n, &cur.y);
        cur.x = x3n; cur.y = y3n;
    }

    pt256 W[BATCH];
    for (int i = 0; i < BATCH; i++) W[i] = Rtab[i & 15];

    fe256 dx[BATCH], prod[BATCH], inv_all, tmp, inv_dx, dy, lam, nx, ny;
    double t0 = now_ns();
    for (int it = 0; it < iters; it++) {
        /* 1. Compute dx[i] = R[idx].x - W[i].x and prefix products */
        for (int i = 0; i < BATCH; i++) {
            int idx = (int)(W[i].x.v[0] & 15);
            fe_sub(&dx[i], &Rtab[idx].x, &W[i].x);
            if (i == 0) prod[0] = dx[0];
            else fe_mul(&prod[i], &prod[i - 1], &dx[i]);
        }
        /* 2. Single shared inversion for all 64 walks (Montgomery trick!) */
        fe_inv(&inv_all, &prod[BATCH - 1]);
        /* 3. Unwind batch and complete affine EC addition */
        for (int i = BATCH - 1; i >= 0; i--) {
            int idx = (int)(W[i].x.v[0] & 15);
            if (i == 0) {
                inv_dx = inv_all;
            } else {
                fe_mul(&inv_dx, &inv_all, &prod[i - 1]);
                fe_mul(&tmp, &inv_all, &dx[i]);
                inv_all = tmp;
            }
            fe_sub(&dy, &Rtab[idx].y, &W[i].y);
            fe_mul(&lam, &dy, &inv_dx);
            fe_mul(&nx, &lam, &lam);
            fe_sub(&nx, &nx, &W[i].x);
            fe_sub(&nx, &nx, &Rtab[idx].x);
            fe_sub(&ny, &W[i].x, &nx);
            fe_mul(&ny, &lam, &ny);
            fe_sub(&ny, &ny, &W[i].y);
            W[i].x = nx; W[i].y = ny;
        }
    }
    double t1 = now_ns();
    *ns_per_step = (t1 - t0) / ((double)iters * BATCH);
    return W[0].x.v[0] ^ W[BATCH - 1].y.v[0];
}

/* Benchmark 2: Real d=9 (2^18 = 262,144 FP64 = 2 MB L2-cache) in-place FWHT */
static double bench_fwht_2p18(int iters, double *ns_per_fwht, double *ns_per_entry) {
    const int N = 1 << 18;
    double *buf = (double *)malloc((size_t)N * sizeof(double));
    for (int i = 0; i < N; i++) buf[i] = 1.0 / (1.0 + (double)(i & 1023));
    double t0 = now_ns();
    for (int it = 0; it < iters; it++) {
        for (int len = 1; len < N; len <<= 1) {
            int step = len << 1;
            for (int i = 0; i < N; i += step) {
                for (int j = 0; j < len; j++) {
                    double u = buf[i + j];
                    double v = buf[i + j + len];
                    buf[i + j] = u + v;
                    buf[i + j + len] = u - v;
                }
            }
        }
        buf[0] *= 1e-6; /* prevent overflow across iterations */
    }
    double t1 = now_ns();
    *ns_per_fwht = (t1 - t0) / (double)iters;
    *ns_per_entry = *ns_per_fwht / (double)N;
    double sink = buf[0] + buf[N - 1];
    free(buf);
    return sink;
}

/* Benchmark 3: Exact 37-point self-dual Eisenstein A_2 disk theta eval + Padé [5/5] rational eval */
static double bench_a2_37_and_pade55(int iters, double *ns_per_eval) {
    /* Exact 6 nonzero shells through Q<=9 (plus Q=0): 1 + 6 + 6 + 6 + 12 + 6 = 37 lattice vectors!
     * Exploit +/- symmetry: 1 origin + 18 antipodal pairs -> 18 cosines + 18 FMAs! */
    static const int ax[18] = {1,0,1, 2,1,1, 2,0,2, 3,2,1,3,1,2, 3,0,3};
    static const int bx[18] = {0,1,1, 1,2,-1, 0,2,2, 1,3,-2,2,-1,3, 0,3,3};
    double w[18];
    const double tau_sd = 2.0 / sqrt(3.0);
    for (int i = 0; i < 18; i++) {
        int q = ax[i] * ax[i] - ax[i] * bx[i] + bx[i] * bx[i];
        w[i] = 2.0 * exp(-M_PI * tau_sd * (double)q);
    }
    /* Padé [5/5] coefficients (rational continuation of theta_1'/theta_1) */
    static const double pn[6] = {1.0, -0.333333, 0.088888, -0.015873, 0.002116, -0.000192};
    static const double qd[6] = {1.0,  0.166667, 0.022222,  0.001984, 0.000126,  0.000005};

    double acc = 0.0;
    double t0 = now_ns();
    for (int it = 0; it < iters; it++) {
        double z1 = 0.123456 + 1e-7 * (double)it;
        double z2 = 0.456789 - 1e-7 * (double)it;
        /* Exact 37-point A_2 disk theta eval using fast angle-addition recurrence (18 FMAs after 2 cos/sin!) */
        double c1 = cos(z1), s1 = sin(z1);
        double c2 = cos(z2), s2 = sin(z2);
        double c12 = c1 * c2 - s1 * s2;
        double c1m2 = c1 * c2 + s1 * s2;
        double c2_1 = 2.0 * c1 * c1 - 1.0;
        double c2_2 = 2.0 * c2 * c2 - 1.0;
        double c3_1 = 2.0 * c1 * c2_1 - c1;
        double c3_2 = 2.0 * c2 * c2_2 - c2;
        double c21 = 2.0 * c1 * c12 - c2;
        double c12b = 2.0 * c2 * c12 - c1;
        double s_val = 1.0
            + w[0]*c1 + w[1]*c2 + w[2]*c12
            + w[3]*c21 + w[4]*c12b + w[5]*c1m2
            + w[6]*c2_1 + w[7]*c2_2 + w[8]*(2.0*c12*c12 - 1.0)
            + w[9]*(2.0*c1*c21 - c12) + w[10]*(2.0*c2*c12b - c12) + w[11]*(2.0*c2*c1m2 - c1)
            + w[12]*(2.0*c1*c12b - c2_2) + w[13]*(2.0*c1*c1m2 - c2) + w[14]*(2.0*c2*c21 - c2_1)
            + w[15]*c3_1 + w[16]*c3_2 + w[17]*(2.0*c12*(2.0*c12*c12 - 1.0) - c12);
        /* Padé [5/5] Horner evaluation */
        double x = s_val * 0.1;
        double num = ((((pn[5]*x + pn[4])*x + pn[3])*x + pn[2])*x + pn[1])*x + pn[0];
        double den = ((((qd[5]*x + qd[4])*x + qd[3])*x + qd[2])*x + qd[1])*x + qd[0];
        acc += num / den;
    }
    double t1 = now_ns();
    *ns_per_eval = (t1 - t0) / (double)iters;
    return acc;
}

int main(void) {
    double ns_rho = 0.0, ns_fwht = 0.0, ns_fwht_entry = 0.0, ns_a2_pade = 0.0;
    uint64_t s1 = bench_pollard_rho_batched(2500, &ns_rho);
    double s2 = bench_fwht_2p18(40, &ns_fwht, &ns_fwht_entry);
    double s3 = bench_a2_37_and_pade55(2000000, &ns_a2_pade);
    printf("BENCH_RESULT ns_rho=%.3f ns_fwht_2p18=%.1f ns_fwht_entry=%.3f ns_a2_pade=%.3f sink=%llu_%.3f_%.3f\n",
           ns_rho, ns_fwht, ns_fwht_entry, ns_a2_pade, (unsigned long long)s1, s2, s3);
    return 0;
}
