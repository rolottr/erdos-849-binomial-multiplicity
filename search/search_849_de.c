/*
 * Generalized near-adjacent binomial collision search:
 *   C(n, k) = C(n - d, k + e)  with 1 <= k, 2*(k + e) <= n - d
 *
 * Algebraic equivalence (exact):
 *   L(n, k) = prod_{i=0}^{d-1} (n - i) * prod_{j=1}^{e} (k + j)
 *   R(n, k) = prod_{m=0}^{d+e-1} (n - k - m)
 *
 * Monotonicity property:
 *   For fixed (d, e) >= (1, 1), L/R is strictly increasing in k, strictly decreasing
 *   in n (fixed k), and strictly increasing under (n, k) -> (n+1, k+1).
 *   When a legal transition k(n) exists (e.g. for sufficiently large n),
 *   k(n+1) lies in {k(n), k(n)+1}; for very small n (such as (d,e,n) = (3,1,7)),
 *   only k = 1 may be legal with L > R.
 *
 * Two modes:
 *   - Small degree (d + e <= 5): exact u128 arithmetic, zero floating point.
 *   - Higher degree (d + e <= 28): long-double log bracket tracking with a five-point
 *     window [k-2, k+2] checked modulo two fixed 61-bit primes. Floating-point bracket
 *     completeness is NOT formally certified; any reported hit must be verified with
 *     exact arbitrary-precision binomial arithmetic.
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;

/* Two large primes < 2^62 (product > 2^122; (u128)a * b never overflows). */
static const uint64_t P1 = 2305843009213693951ULL; /* 2^61 - 1 (Mersenne prime) */
static const uint64_t P2 = 4611686018427387847ULL; /* 2^62 - 57 (prime) */

static inline u128 eval_L_u128(uint64_t n, uint64_t k, int d, int e) {
    u128 res = 1;
    for (int i = 0; i < d; i++) res *= (u128)(n - (uint64_t)i);
    for (int j = 1; j <= e; j++) res *= (u128)(k + (uint64_t)j);
    return res;
}

static inline u128 eval_R_u128(uint64_t n, uint64_t k, int d, int e) {
    u128 res = 1;
    uint64_t base = n - k;
    for (int m = 0; m < d + e; m++) res *= (u128)(base - (uint64_t)m);
    return res;
}

static int check_mod_exact(uint64_t n, uint64_t k, int d, int e) {
    if (k < 1 || 2 * (k + (uint64_t)e) > n - (uint64_t)d) return 0;
    uint64_t L1 = 1, R1 = 1;
    uint64_t L2 = 1, R2 = 1;
    for (int i = 0; i < d; i++) {
        uint64_t v = n - (uint64_t)i;
        L1 = (uint64_t)(((u128)L1 * (v % P1)) % P1);
        L2 = (uint64_t)(((u128)L2 * (v % P2)) % P2);
    }
    for (int j = 1; j <= e; j++) {
        uint64_t v = k + (uint64_t)j;
        L1 = (uint64_t)(((u128)L1 * (v % P1)) % P1);
        L2 = (uint64_t)(((u128)L2 * (v % P2)) % P2);
    }
    uint64_t base = n - k;
    for (int m = 0; m < d + e; m++) {
        uint64_t v = base - (uint64_t)m;
        R1 = (uint64_t)(((u128)R1 * (v % P1)) % P1);
        R2 = (uint64_t)(((u128)R2 * (v % P2)) % P2);
    }
    return (L1 == R1) && (L2 == R2);
}

/* Exact u128 two-pointer scan for d + e <= 5 (valid up to n_max where n_max^(d+e) < 2^128). */
static uint64_t scan_exact_u128(int d, int e, uint64_t n_max, int verbose) {
    uint64_t hits = 0;
    uint64_t n_min = (uint64_t)(d + 2 * e + 2);
    uint64_t k = 1;
    for (uint64_t n = n_min; n <= n_max; n++) {
        uint64_t k_lim = (n - (uint64_t)d) / 2 - (uint64_t)e;
        if (k_lim < 1) continue;
        if (k > k_lim) k = k_lim;

        u128 L = eval_L_u128(n, k, d, e);
        u128 R = eval_R_u128(n, k, d, e);
        if (L == R) {
            hits++;
            if (verbose) {
                printf("DE_HIT_EXACT d=%d e=%d n=%llu k=%llu pair=(%llu,%llu)==(%llu,%llu)\n",
                       d, e, (unsigned long long)n, (unsigned long long)k,
                       (unsigned long long)n, (unsigned long long)k,
                       (unsigned long long)(n - (uint64_t)d),
                       (unsigned long long)(k + (uint64_t)e));
                fflush(stdout);
            }
        }
        /* Advance k if k+1 still has L <= R (by theorem, at most +1 step per n, loop for safety at small n) */
        while (k < k_lim) {
            u128 L1 = eval_L_u128(n, k + 1, d, e);
            u128 R1 = eval_R_u128(n, k + 1, d, e);
            if (L1 < R1) {
                k++;
            } else if (L1 == R1) {
                k++;
                hits++;
                if (verbose) {
                    printf("DE_HIT_EXACT d=%d e=%d n=%llu k=%llu pair=(%llu,%llu)==(%llu,%llu)\n",
                           d, e, (unsigned long long)n, (unsigned long long)k,
                           (unsigned long long)n, (unsigned long long)k,
                           (unsigned long long)(n - (uint64_t)d),
                           (unsigned long long)(k + (uint64_t)e));
                    fflush(stdout);
                }
                break;
            } else {
                break;
            }
        }
    }
    return hits;
}

static inline long double log_diff(uint64_t n, uint64_t k, int d, int e) {
    long double s = 0.0L;
    for (int i = 0; i < d; i++) s += logl((long double)(n - (uint64_t)i));
    for (int j = 1; j <= e; j++) s += logl((long double)(k + (uint64_t)j));
    uint64_t base = n - k;
    for (int m = 0; m < d + e; m++) s -= logl((long double)(base - (uint64_t)m));
    return s;
}

/* General degree scan using monotone pointer + exact dual-prime check on [k-2, k+2]. */
static uint64_t scan_general_de(int d, int e, uint64_t n_max, int verbose) {
    uint64_t hits = 0;
    uint64_t n_min = (uint64_t)(d + 2 * e + 2);
    uint64_t k = 1;
    for (uint64_t n = n_min; n <= n_max; n++) {
        uint64_t k_lim = (n - (uint64_t)d) / 2 - (uint64_t)e;
        if (k_lim < 1) continue;
        if (k > k_lim) k = k_lim;

        while (k < k_lim && log_diff(n, k + 1, d, e) <= 0.0L) {
            k++;
        }
        /* Check a 5-point safety window around k with exact dual-61-bit-prime arithmetic */
        uint64_t k_lo = (k > 2) ? (k - 2) : 1;
        uint64_t k_hi = (k + 2 <= k_lim) ? (k + 2) : k_lim;
        for (uint64_t kc = k_lo; kc <= k_hi; kc++) {
            if (check_mod_exact(n, kc, d, e)) {
                /* Verify log_diff is tiny to rule out accidental modular coincidence */
                long double ld = fabsl(log_diff(n, kc, d, e));
                if (ld < 1e-9L) {
                    hits++;
                    if (verbose) {
                        printf("DE_HIT_MOD d=%d e=%d n=%llu k=%llu pair=(%llu,%llu)==(%llu,%llu)\n",
                               d, e, (unsigned long long)n, (unsigned long long)kc,
                               (unsigned long long)n, (unsigned long long)kc,
                               (unsigned long long)(n - (uint64_t)d),
                               (unsigned long long)(kc + (uint64_t)e));
                        fflush(stdout);
                    }
                }
            }
        }
    }
    return hits;
}

static int run_self_test(void) {
    /* 1. Lind family (d=1, e=1) up to n=10^6 must find 6 solutions:
     *    15, 104, 714, 4895, 33552, 229970 */
    uint64_t h11 = scan_exact_u128(1, 1, 1000000ULL, 0);
    if (h11 != 6) {
        fprintf(stderr, "SELF-TEST FAIL: (1,1) up to 1e6 expected 6 hits, got %llu\n",
                (unsigned long long)h11);
        return 1;
    }
    uint64_t h11_gen = scan_general_de(1, 1, 1000000ULL, 0);
    if (h11_gen != 6) {
        fprintf(stderr, "SELF-TEST FAIL: general (1,1) up to 1e6 expected 6 hits, got %llu\n",
                (unsigned long long)h11_gen);
        return 1;
    }
    /* 2. Known sporadic collisions: (6,1) at (16,2)==(10,3)=120 and (11,2) at (21,2)==(10,4)=210 */
    uint64_t h61 = scan_general_de(6, 1, 1000ULL, 0);
    if (h61 < 1) {
        fprintf(stderr, "SELF-TEST FAIL: (6,1) missed C(16,2)=C(10,3)=120\n");
        return 1;
    }
    uint64_t h112 = scan_general_de(11, 2, 1000ULL, 0);
    if (h112 < 1) {
        fprintf(stderr, "SELF-TEST FAIL: (11,2) missed C(21,2)=C(10,4)=210\n");
        return 1;
    }
    printf("SELF-TEST PASS: (1,1) found all 6 Lind hits <= 1e6; (6,1) and (11,2) sporadic hits verified.\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--self-test") == 0) {
        return run_self_test();
    }

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    uint64_t total_hits = 0;

    /* Part 1: Deep exact u128 scan for all small-degree curves (d + e <= 5, (d,e) != (1,1)) */
    /* Degree 3: (2,1), (1,2) up to n = 10^8 (exact u128: (10^8)^3 = 10^24 < 2^128) */
    int deg3[2][2] = {{2, 1}, {1, 2}};
    for (int idx = 0; idx < 2; idx++) {
        int d = deg3[idx][0], e = deg3[idx][1];
        uint64_t h = scan_exact_u128(d, e, 100000000ULL, 1);
        total_hits += h;
        printf("SUMMARY_EXACT d=%d e=%d n_max=100000000 hits=%llu\n", d, e, (unsigned long long)h);
        fflush(stdout);
    }

    /* Degree 4: (3,1), (2,2), (1,3) up to n = 2*10^7 (exact u128: (2e7)^4 = 1.6e29 < 2^128) */
    int deg4[3][2] = {{3, 1}, {2, 2}, {1, 3}};
    for (int idx = 0; idx < 3; idx++) {
        int d = deg4[idx][0], e = deg4[idx][1];
        uint64_t h = scan_exact_u128(d, e, 20000000ULL, 1);
        total_hits += h;
        printf("SUMMARY_EXACT d=%d e=%d n_max=20000000 hits=%llu\n", d, e, (unsigned long long)h);
        fflush(stdout);
    }

    /* Degree 5: (4,1), (3,2), (2,3), (1,4) up to n = 5*10^6 (exact u128: (5e6)^5 = 3.125e33 < 2^128) */
    int deg5[4][2] = {{4, 1}, {3, 2}, {2, 3}, {1, 4}};
    for (int idx = 0; idx < 4; idx++) {
        int d = deg5[idx][0], e = deg5[idx][1];
        uint64_t h = scan_exact_u128(d, e, 5000000ULL, 1);
        total_hits += h;
        printf("SUMMARY_EXACT d=%d e=%d n_max=5000000 hits=%llu\n", d, e, (unsigned long long)h);
        fflush(stdout);
    }

    /* Part 2: General scan over all 1 <= d <= 16, 1 <= e <= 12 with d + e >= 6 up to n = 500,000 */
    uint64_t gen_pairs = 0, gen_hits = 0;
    for (int d = 1; d <= 16; d++) {
        for (int e = 1; e <= 12; e++) {
            if (d + e <= 5) continue;
            gen_pairs++;
            uint64_t h = scan_general_de(d, e, 500000ULL, 1);
            gen_hits += h;
            total_hits += h;
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;
    printf("DONE_DE deg3_n=1e8 deg4_n=2e7 deg5_n=5e6 gen_pairs=%llu gen_n=500000 gen_hits=%llu total_hits=%llu elapsed=%.3fs\n",
           (unsigned long long)gen_pairs, (unsigned long long)gen_hits,
           (unsigned long long)total_hits, elapsed);
    return 0;
}
