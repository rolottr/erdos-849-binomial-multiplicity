/*
 * Exact __uint128_t multi-column min-heap collision search for Erdős Problem #849
 * (Singmaster's binomial coefficient multiplicity problem).
 *
 * Completeness guarantees:
 *   - With k_min = 4 and bound B (<= 10^37):
 *     Exhaustively finds EVERY integer a <= B with half-triangle multiplicity |S(a)| >= 4
 *     (and every collision with |S(a)| >= 3 involving any k >= 4).
 *     Proof: columns k in {1,2,3} contribute at most 3 elements to S(a), so |S(a)| >= 4
 *     implies existence of k >= 4 with C(n,k) = a <= B.
 *   - With k_min = 5 and bound B (<= 10^37):
 *     Exhaustively finds EVERY integer a <= B with half-triangle multiplicity |S(a)| >= 5
 *     (and every collision with |S(a)| >= 3 involving any k >= 5).
 *     Proof: columns k in {1,2,3,4} contribute at most 4 elements to S(a), so |S(a)| >= 5
 *     implies existence of k >= 5 with C(n,k) = a <= B.
 *
 * Arithmetic:
 *   - All comparisons and collision verdicts use exact 128-bit unsigned integers (u128).
 *   - Floating point (sqrtl / cbrtl) is used ONLY as an initial seed, immediately corrected
 *     and verified by exact u128 inequalities and exact binomial equality.
 *   - Zero overflow: B <= 10^37 implies 24*B + 1 <= 2.4e38 + 1 < 2^128 (~3.4028e38).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;

#define MAX_COLS 80
#define M1 64u
#define M2 315u   /* 9 * 5 * 7 */
#define M3 2431u  /* 11 * 13 * 17 */

static uint8_t ok2_m1[M1], ok2_m2[M2], ok2_m3[M3];
static uint8_t ok3_m1[M1], ok3_m2[M2], ok3_m3[M3];
static uint8_t ok4_m1[M1], ok4_m2[M2], ok4_m3[M3];
static uint32_t pow2_64_mod_m2;
static uint32_t pow2_64_mod_m3;

static void print_u128(u128 x, FILE *out) {
    char buf[64];
    int pos = 0;
    if (x == 0) {
        fputc('0', out);
        return;
    }
    while (x > 0) {
        buf[pos++] = (char)('0' + (unsigned)(x % 10));
        x /= 10;
    }
    while (pos > 0) {
        fputc(buf[--pos], out);
    }
}

static u128 pow10_u128(int exp) {
    u128 v = 1;
    for (int i = 0; i < exp; i++) {
        v *= 10;
    }
    return v;
}

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b != 0) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static u128 exact_choose_small_k(uint64_t n, uint32_t k) {
    if (k > n) return 0;
    if (k > n - k) k = (uint32_t)(n - k);
    u128 res = 1;
    for (uint32_t i = 1; i <= k; i++) {
        uint64_t num = n - k + i;
        uint64_t g = gcd64(num, i);
        num /= g;
        uint64_t den = i / g;
        res = (res / den) * (u128)num;
    }
    return res;
}

static void init_mod_tables(void) {
    pow2_64_mod_m2 = (uint32_t)((((u128)1) << 64) % M2);
    pow2_64_mod_m3 = (uint32_t)((((u128)1) << 64) % M3);

    /* Exact residue tables using periodicity: C(m + k!*M, k) == C(m, k) (mod M). */
    for (uint64_t m = 4; m < 4 + 2u * M1; m++) ok2_m1[(m * (m - 1) / 2) % M1] = 1;
    for (uint64_t m = 4; m < 4 + 2u * M2; m++) ok2_m2[(m * (m - 1) / 2) % M2] = 1;
    for (uint64_t m = 4; m < 4 + 2u * M3; m++) ok2_m3[(m * (m - 1) / 2) % M3] = 1;

    for (uint64_t m = 4; m < 4 + 6u * M1; m++) {
        u128 v = (u128)m * (m - 1) * (m - 2) / 6;
        ok3_m1[(uint32_t)(v % M1)] = 1;
    }
    for (uint64_t m = 4; m < 4 + 6u * M2; m++) {
        u128 v = (u128)m * (m - 1) * (m - 2) / 6;
        ok3_m2[(uint32_t)(v % M2)] = 1;
    }
    for (uint64_t m = 4; m < 4 + 6u * M3; m++) {
        u128 v = (u128)m * (m - 1) * (m - 2) / 6;
        ok3_m3[(uint32_t)(v % M3)] = 1;
    }

    for (uint64_t m = 4; m < 4 + 24u * M1; m++) {
        u128 v = (u128)m * (m - 1) * (m - 2) * (m - 3) / 24;
        ok4_m1[(uint32_t)(v % M1)] = 1;
    }
    for (uint64_t m = 4; m < 4 + 24u * M2; m++) {
        u128 v = (u128)m * (m - 1) * (m - 2) * (m - 3) / 24;
        ok4_m2[(uint32_t)(v % M2)] = 1;
    }
    for (uint64_t m = 4; m < 4 + 24u * M3; m++) {
        u128 v = (u128)m * (m - 1) * (m - 2) * (m - 3) / 24;
        ok4_m3[(uint32_t)(v % M3)] = 1;
    }
}

static inline uint32_t mod_m2(u128 a) {
    uint64_t hi = (uint64_t)(a >> 64);
    uint64_t lo = (uint64_t)a;
    return (uint32_t)(((hi % M2) * (uint64_t)pow2_64_mod_m2 + (lo % M2)) % M2);
}

static inline uint32_t mod_m3(u128 a) {
    uint64_t hi = (uint64_t)(a >> 64);
    uint64_t lo = (uint64_t)a;
    return (uint32_t)(((hi % M3) * (uint64_t)pow2_64_mod_m3 + (lo % M3)) % M3);
}

/* Exact floor(sqrt(x)) for x < 2^128 (so result fits in uint64_t, <= 2^64 - 1). */
static inline uint64_t isqrt128(u128 x) {
    if (x == 0) return 0;
    long double approx = sqrtl((long double)x);
    uint64_t r;
    if (approx >= 18446744073709551615.0L) {
        r = UINT64_MAX;
    } else {
        r = (uint64_t)approx;
    }
    /* Newton refinement + exact u128 correction */
    for (int it = 0; it < 4; it++) {
        if (r == 0) { r = 1; break; }
        u128 q = x / r;
        u128 next = ((u128)r + q) >> 1;
        uint64_t rn = (next > UINT64_MAX) ? UINT64_MAX : (uint64_t)next;
        if (rn == r) break;
        r = rn;
    }
    while ((u128)r * (u128)r > x) r--;
    while (r < UINT64_MAX && (u128)(r + 1) * (u128)(r + 1) <= x) r++;
    return r;
}

/* Exact floor(cbrt(x)) for x < 2^128 (result <= 6981463658331 < 2^43). */
static inline uint64_t icbrt128(u128 x) {
    if (x == 0) return 0;
    const uint64_t CBRT_U128_MAX = 6981463658331ULL; /* floor((2^128 - 1)^(1/3)) */
    uint64_t r = (uint64_t)cbrtl((long double)x);
    if (r == 0) r = 1;
    if (r > CBRT_U128_MAX) r = CBRT_U128_MAX;
    while ((u128)r * r * r > x) r--;
    while (r < CBRT_U128_MAX && (u128)(r + 1) * (r + 1) * (r + 1) <= x) r++;
    return r;
}

/* Exact test: exists m >= 4 with C(m, 2) == a. Returns m or 0. */
static inline uint64_t test_k2(u128 a) {
    if (!ok2_m1[(uint32_t)a & (M1 - 1u)]) return 0;
    if (!ok2_m2[mod_m2(a)]) return 0;
    if (!ok2_m3[mod_m3(a)]) return 0;
    u128 two_a = a << 1;
    uint64_t s = isqrt128(two_a);
    uint64_t m = s + 1;
    if (m >= 4 && (u128)m * (u128)(m - 1) == two_a) return m;
    return 0;
}

/* Exact test: exists m >= 6 with C(m, 3) == a. Returns m or 0. */
static inline uint64_t test_k3(u128 a) {
    if (!ok3_m1[(uint32_t)a & (M1 - 1u)]) return 0;
    if (!ok3_m2[mod_m2(a)]) return 0;
    if (!ok3_m3[mod_m3(a)]) return 0;
    u128 six_a = a * 6;
    uint64_t s = icbrt128(six_a);
    uint64_t m = s + 2;
    if (m >= 6 && (u128)m * (u128)(m - 1) * (u128)(m - 2) == six_a) return m;
    return 0;
}

/* Exact test: exists m >= 8 with C(m, 4) == a (requires 24*a + 1 < 2^128). Returns m or 0. */
static inline uint64_t test_k4(u128 a) {
    if (!ok4_m1[(uint32_t)a & (M1 - 1u)]) return 0;
    if (!ok4_m2[mod_m2(a)]) return 0;
    if (!ok4_m3[mod_m3(a)]) return 0;
    u128 target = a * 24 + 1;
    uint64_t s = isqrt128(target);
    if ((u128)s * (u128)s != target) return 0;
    u128 disc = (u128)s * 4 + 5;
    uint64_t t = isqrt128(disc);
    if ((u128)t * (u128)t != disc) return 0;
    if ((t & 1u) == 0 || t < 13) return 0;
    uint64_t m = (t + 3) >> 1;
    if (m >= 8 && (u128)m * (m - 1) * (m - 2) * (m - 3) == a * 24) return m;
    return 0;
}

typedef struct {
    u128 val;
    uint64_t n;
    uint32_t k;
    /* Fast Pascal finite-difference state for k <= 8 */
    int use_diff;
    u128 diff[9]; /* diff[j] = C(n, j) for j = 0..k */
} Stream;

static int advance_stream(Stream *st, u128 limit) {
    if (st->use_diff) {
        uint32_t k = st->k;
        if (st->diff[k] > limit - st->diff[k - 1]) return 0;
        for (uint32_t j = k; j >= 1; j--) {
            st->diff[j] += st->diff[j - 1];
        }
        st->n += 1;
        st->val = st->diff[k];
        return 1;
    } else {
        uint64_t n1 = st->n + 1;
        uint64_t d = n1 - st->k;
        uint64_t g = gcd64(n1, d);
        uint64_t num = n1 / g;
        uint64_t den = d / g;
        if (st->val % den != 0) {
            fprintf(stderr, "INTERNAL ERROR: divisibility invariant failed at n=%llu k=%u\n",
                    (unsigned long long)st->n, st->k);
            exit(3);
        }
        u128 q = st->val / den;
        if (q > limit / num) return 0;
        st->val = q * (u128)num;
        st->n = n1;
        return 1;
    }
}

typedef struct {
    Stream *arr[MAX_COLS];
    int size;
} MinHeap;

static inline int stream_less(const Stream *a, const Stream *b) {
    if (a->val != b->val) return a->val < b->val;
    return a->k < b->k;
}

static void heap_push(MinHeap *h, Stream *s) {
    int i = h->size++;
    h->arr[i] = s;
    while (i > 0) {
        int p = (i - 1) >> 1;
        if (stream_less(h->arr[i], h->arr[p])) {
            Stream *tmp = h->arr[i];
            h->arr[i] = h->arr[p];
            h->arr[p] = tmp;
            i = p;
        } else {
            break;
        }
    }
}

static void heap_sift_down(MinHeap *h, int i) {
    int n = h->size;
    while (1) {
        int l = (i << 1) + 1;
        int r = l + 1;
        int best = i;
        if (l < n && stream_less(h->arr[l], h->arr[best])) best = l;
        if (r < n && stream_less(h->arr[r], h->arr[best])) best = r;
        if (best == i) break;
        Stream *tmp = h->arr[i];
        h->arr[i] = h->arr[best];
        h->arr[best] = tmp;
        i = best;
    }
}

typedef struct {
    uint64_t total_popped;
    uint64_t unique_vals;
    uint64_t hits_mult3;
    uint64_t hits_mult4;
    uint64_t hits_mult5_plus;
    uint32_t max_k_used;
    int max_mult_seen;
    u128 max_mult_val;
} SearchStats;

static SearchStats run_search(uint32_t k_min, u128 limit, int report_thresh, int verbose) {
    Stream streams[MAX_COLS];
    MinHeap heap;
    heap.size = 0;

    SearchStats stats;
    memset(&stats, 0, sizeof(stats));

    for (uint32_t k = k_min; k < MAX_COLS; k++) {
        /* Compute C(2k, k) carefully */
        u128 c = 1;
        int ok = 1;
        for (uint32_t i = 1; i <= k; i++) {
            uint64_t num = k + i;
            uint64_t g = gcd64(num, i);
            uint64_t n_part = num / g;
            uint64_t d_part = i / g;
            u128 q = c / d_part;
            if (q > limit / n_part) {
                ok = 0;
                break;
            }
            c = q * (u128)n_part;
        }
        if (!ok) break;
        Stream *st = &streams[k];
        st->k = k;
        st->n = 2u * k;
        st->val = c;
        if (k <= 8) {
            st->use_diff = 1;
            for (uint32_t j = 0; j <= k; j++) {
                st->diff[j] = exact_choose_small_k(st->n, j);
            }
        } else {
            st->use_diff = 0;
        }
        heap_push(&heap, st);
        stats.max_k_used = k;
    }

    uint64_t rep_n[MAX_COLS + 4];
    uint32_t rep_k[MAX_COLS + 4];

    while (heap.size > 0) {
        u128 cur = heap.arr[0]->val;
        int cnt = 0;

        /* Collect all k >= k_min representations equal to cur */
        while (heap.size > 0 && heap.arr[0]->val == cur) {
            Stream *top = heap.arr[0];
            rep_n[cnt] = top->n;
            rep_k[cnt] = top->k;
            cnt++;
            stats.total_popped++;
            if (advance_stream(top, limit)) {
                heap_sift_down(&heap, 0);
            } else {
                heap.arr[0] = heap.arr[--heap.size];
                if (heap.size > 0) heap_sift_down(&heap, 0);
            }
        }
        stats.unique_vals++;

        /* Add exact checks for smaller columns k = 2, 3, 4 (< k_min) plus k = 1 */
        int total_mult = 1 + cnt; /* +1 for k = 1, n = cur */
        uint64_t m2 = 0, m3 = 0, m4 = 0;
        if (k_min > 2) {
            m2 = test_k2(cur);
            if (m2) total_mult++;
        }
        if (k_min > 3) {
            m3 = test_k3(cur);
            if (m3) total_mult++;
        }
        if (k_min > 4) {
            m4 = test_k4(cur);
            if (m4) total_mult++;
        }

        if (total_mult > stats.max_mult_seen) {
            stats.max_mult_seen = total_mult;
            stats.max_mult_val = cur;
        }
        if (total_mult == 3) stats.hits_mult3++;
        else if (total_mult == 4) stats.hits_mult4++;
        else if (total_mult >= 5) stats.hits_mult5_plus++;

        if (verbose && total_mult >= report_thresh) {
            printf("HIT mult=%d a=", total_mult);
            print_u128(cur, stdout);
            printf(" reps=[(a,1)");
            if (m2) printf(",(%llu,2)", (unsigned long long)m2);
            if (m3) printf(",(%llu,3)", (unsigned long long)m3);
            if (m4) printf(",(%llu,4)", (unsigned long long)m4);
            for (int j = 0; j < cnt; j++) {
                printf(",(%llu,%u)", (unsigned long long)rep_n[j], rep_k[j]);
            }
            printf("]\n");
            fflush(stdout);
        }
    }

    return stats;
}

static int run_self_test(void) {
    /* 1. Verify exact k=2,3,4 detectors on known positives and near-miss negatives */
    if (test_k2(3003) != 78) { fprintf(stderr, "FAIL: test_k2(3003)\n"); return 1; }
    if (test_k2(3004) != 0)  { fprintf(stderr, "FAIL: test_k2(3004)\n"); return 1; }
    if (test_k3(120) != 10)  { fprintf(stderr, "FAIL: test_k3(120)\n"); return 1; }
    if (test_k3(7140) != 36) { fprintf(stderr, "FAIL: test_k3(7140)\n"); return 1; }
    if (test_k3(3003) != 0)  { fprintf(stderr, "FAIL: test_k3(3003)\n"); return 1; }
    if (test_k4(210) != 10)  { fprintf(stderr, "FAIL: test_k4(210)\n"); return 1; }
    if (test_k4(211) != 0)   { fprintf(stderr, "FAIL: test_k4(211)\n"); return 1; }

    /* Large 128-bit test: C(10^9, 4) and C(10^18, 2) */
    u128 big4 = exact_choose_small_k(1000000000ULL, 4);
    if (test_k4(big4) != 1000000000ULL) { fprintf(stderr, "FAIL: test_k4(C(1e9,4))\n"); return 1; }
    if (test_k4(big4 + 1) != 0)         { fprintf(stderr, "FAIL: test_k4(C(1e9,4)+1)\n"); return 1; }
    u128 big3 = exact_choose_small_k(1000000000000ULL, 3);
    if (test_k3(big3) != 1000000000000ULL) { fprintf(stderr, "FAIL: test_k3(C(1e12,3))\n"); return 1; }
    if (test_k3(big3 - 1) != 0)            { fprintf(stderr, "FAIL: test_k3(C(1e12,3)-1)\n"); return 1; }
    u128 big2 = exact_choose_small_k(4000000000000000000ULL, 2);
    if (test_k2(big2) != 4000000000000000000ULL) { fprintf(stderr, "FAIL: test_k2(C(4e18,2))\n"); return 1; }
    if (test_k2(big2 + 1) != 0)                  { fprintf(stderr, "FAIL: test_k2(C(4e18,2)+1)\n"); return 1; }

    /* 2. Small complete pass k_min=4, B=10^6 must find 210, 11628, 24310 (mult 3) and 3003 (mult 4) */
    SearchStats s4 = run_search(4, pow10_u128(6), 3, 0);
    if (s4.hits_mult3 != 3 || s4.hits_mult4 != 1 || s4.hits_mult5_plus != 0 || s4.max_mult_val != 3003) {
        fprintf(stderr, "FAIL: small k_min=4 pass got m3=%llu m4=%llu m5=%llu\n",
                (unsigned long long)s4.hits_mult3, (unsigned long long)s4.hits_mult4,
                (unsigned long long)s4.hits_mult5_plus);
        return 1;
    }

    /* 3. Small complete pass k_min=5, B=10^6 must find 11628, 24310 (mult 3) and 3003 (mult 4) */
    SearchStats s5 = run_search(5, pow10_u128(6), 3, 0);
    if (s5.hits_mult3 != 2 || s5.hits_mult4 != 1 || s5.hits_mult5_plus != 0 || s5.max_mult_val != 3003) {
        fprintf(stderr, "FAIL: small k_min=5 pass got m3=%llu m4=%llu m5=%llu\n",
                (unsigned long long)s5.hits_mult3, (unsigned long long)s5.hits_mult4,
                (unsigned long long)s5.hits_mult5_plus);
        return 1;
    }

    printf("SELF-TEST PASS: exact u128 detectors (up to 10^37) and k_min=4,5 small passes verified.\n");
    return 0;
}

int main(int argc, char **argv) {
    init_mod_tables();

    if (argc == 2 && strcmp(argv[1], "--self-test") == 0) {
        return run_self_test();
    }
    if (argc < 3) {
        fprintf(stderr, "Usage: %s --self-test | %s <k_min> <log10_bound> [report_thresh]\n", argv[0], argv[0]);
        return 2;
    }

    uint32_t k_min = (uint32_t)atoi(argv[1]);
    int exp10 = atoi(argv[2]);
    int thresh = (argc >= 4) ? atoi(argv[3]) : 3;

    if (k_min < 2 || k_min > 5 || exp10 < 1 || exp10 > 37) {
        fprintf(stderr, "Invalid args: need 2 <= k_min <= 5 and 1 <= log10_bound <= 37\n");
        return 2;
    }

    u128 limit = pow10_u128(exp10);
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    printf("START k_min=%u bound=10^%d report_thresh=%d\n", k_min, exp10, thresh);
    fflush(stdout);
    SearchStats st = run_search(k_min, limit, thresh, 1);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;

    printf("DONE k_min=%u bound=10^%d max_k=%u popped=%llu unique=%llu mult3=%llu mult4=%llu mult5plus=%llu max_mult=%d max_mult_val=",
           k_min, exp10, st.max_k_used,
           (unsigned long long)st.total_popped,
           (unsigned long long)st.unique_vals,
           (unsigned long long)st.hits_mult3,
           (unsigned long long)st.hits_mult4,
           (unsigned long long)st.hits_mult5_plus,
           st.max_mult_seen);
    print_u128(st.max_mult_val, stdout);
    printf(" elapsed=%.3fs\n", elapsed);
    return 0;
}
