#!/usr/bin/env python3
"""Check-first verification script for Erdős Problem #849 (Singmaster multiplicity).

Verifies all structural lemmas, small exact multiplicities, minimality of 3003,
cutoff reductions, Singmaster logarithmic upper bounds, prime exact-multiplicity
families, and Lind's Fibonacci infinite family using exact integer arithmetic.

Rules:
- Exact integer arithmetic only (no floating-point decisions).
- Explicit `raise SystemExit(...)` on every violation (never `assert`).
- Includes `--self-test` with planted false claims that must all be caught.
"""

from __future__ import annotations

import argparse
import math
import sys


def fail(msg: str) -> None:
    raise SystemExit(f"CHECK FAILED: {msg}")


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def rep_set_exact(a: int) -> list[int]:
    """Return sorted exact list of n in {n | exists k >= 1, 2*k <= n, C(n,k) = a}."""
    if a < 2:
        return []
    res = {a}  # k = 1 gives n = a
    # For k >= 2, 2*k <= n implies C(n, 2) <= C(n, k) = a, so n*(n-1) <= 2*a.
    m_bound = math.isqrt(2 * a) + 2
    for n in range(4, m_bound + 1):
        if math.comb(n, 2) > a:
            break
        for k in range(2, n // 2 + 1):
            val = math.comb(n, k)
            if val == a:
                res.add(n)
                break
            if val > a:
                break
    return sorted(res)


def pair_set_exact(a: int) -> list[tuple[int, int]]:
    """Return list of (n, k) with 1 <= k, 2*k <= n, C(n, k) = a sorted by k."""
    if a < 2:
        return []
    pairs = [(a, 1)]
    m_bound = math.isqrt(2 * a) + 2
    for n in range(4, m_bound + 1):
        if math.comb(n, 2) > a:
            break
        for k in range(2, n // 2 + 1):
            val = math.comb(n, k)
            if val == a:
                pairs.append((n, k))
                break
            if val > a:
                break
    pairs.sort(key=lambda p: p[1])
    return pairs


def fib_table(limit: int) -> list[int]:
    f = [0, 1]
    while len(f) <= limit:
        f.append(f[-1] + f[-2])
    return f


def check_strict_monotonicity(max_n: int = 60) -> None:
    for n in range(0, max_n + 1):
        for k in range(0, n // 2):
            if not (math.comb(n, k) < math.comb(n, k + 1)):
                fail(f"Row monotonicity failed at n={n}, k={k}")
    for k in range(1, max_n // 2 + 1):
        for n in range(k, max_n):
            if not (math.comb(n, k) < math.comb(n + 1, k)):
                fail(f"Column monotonicity failed at n={n}, k={k}")


def check_cutoff_reduction(max_a: int = 5000) -> None:
    if rep_set_exact(0) != []:
        fail(f"repSet(0) expected [], got {rep_set_exact(0)}")
    if rep_set_exact(1) != []:
        fail(f"repSet(1) expected [], got {rep_set_exact(1)}")
    for a in range(2, max_a + 1):
        M = math.isqrt(2 * a) + 1
        if not (a < math.comb(M + 1, 2)):
            fail(f"Cutoff M={M} failed a < C(M+1, 2) for a={a}")
        expected = rep_set_exact(a)
        # Recompute via explicit cutoff formula
        via_cutoff = {a}
        for n in range(4, M + 1):
            for k in range(2, n // 2 + 1):
                if math.comb(n, k) == a:
                    via_cutoff.add(n)
                    break
        if sorted(via_cutoff) != expected:
            fail(f"Cutoff mismatch at a={a}: {sorted(via_cutoff)} vs {expected}")


def check_small_witnesses_and_minimality(limit_a: int = 30000, wrong_3003_card: int | None = None) -> None:
    expected_witnesses = {
        2: [2],
        6: [4, 6],
        120: [10, 16, 120],
        3003: [14, 15, 78, 3003],
    }
    for a, exp in expected_witnesses.items():
        got = rep_set_exact(a)
        if got != exp:
            fail(f"Witness mismatch at a={a}: expected {exp}, got {got}")
    target_3003 = 4 if wrong_3003_card is None else wrong_3003_card
    if len(rep_set_exact(3003)) != target_3003:
        fail(f"|repSet(3003)| expected {target_3003}, got {len(rep_set_exact(3003))}")

    # Exhaustively collect all k >= 2 entries <= limit_a
    by_val: dict[int, list[tuple[int, int]]] = {}
    m_bound = math.isqrt(2 * limit_a) + 2
    for n in range(4, m_bound + 1):
        if math.comb(n, 2) > limit_a:
            break
        for k in range(2, n // 2 + 1):
            v = math.comb(n, k)
            if v > limit_a:
                break
            by_val.setdefault(v, []).append((n, k))

    mult_ge_3 = []
    for v, pairs in sorted(by_val.items()):
        # Add k = 1 pair (v, 1)
        all_pairs = sorted(pairs + [(v, 1)], key=lambda p: p[1])
        # Check anti-monotonicity: k strictly increasing => n strictly decreasing
        for idx in range(len(all_pairs) - 1):
            n1, k1 = all_pairs[idx]
            n2, k2 = all_pairs[idx + 1]
            if not (k1 < k2 and n1 > n2):
                fail(f"Anti-monotonicity failed at v={v}: {(n1, k1)} vs {(n2, k2)}")
        if len(all_pairs) >= 3:
            mult_ge_3.append((v, len(all_pairs), all_pairs))
        if v < 3003 and len(all_pairs) >= 4:
            fail(f"Minimality of 3003 failed at v={v}: {all_pairs}")

    expected_ge_3_vals = [120, 210, 1540, 3003, 7140, 11628, 24310]
    got_vals = [x[0] for x in mult_ge_3]
    if limit_a == 30000 and got_vals != expected_ge_3_vals:
        fail(f"Expected mult>=3 up to 30000 to be {expected_ge_3_vals}, got {got_vals}")

    # Also check the exact 17 candidates with k >= 4 and val < 3003
    cands_k4 = []
    for k in range(4, 10):
        if math.comb(2 * k, k) >= 3003:
            break
        n = 2 * k
        while math.comb(n, k) < 3003:
            cands_k4.append((n, k, math.comb(n, k)))
            n += 1
    if len(cands_k4) != 17:
        fail(f"Expected 17 candidates with k>=4 and C(n,k)<3003, got {len(cands_k4)}")
    for n, k, v in cands_k4:
        if len(rep_set_exact(v)) > 3:
            fail(f"Candidate {(n, k, v)} has mult > 3")


def check_log_bounds(max_k: int = 100, max_a: int = 30000, use_false_base: bool = False) -> None:
    for k in range(0, max_k + 1):
        cb = math.comb(2 * k, k)
        base = 4 if use_false_base else 2
        if cb < base ** k:
            fail(f"Central binomial bound {base}^k <= C(2k,k) failed at k={k}: {base**k} > {cb}")
        if k >= 1:
            if cb < 2 * (3 ** (k - 1)):
                fail(f"Central binomial bound 2*3^(k-1) <= C(2k,k) failed at k={k}")

    # Check Singmaster upper bounds for all 2 <= a <= max_a using precomputed multiplicities
    by_val: dict[int, int] = {}
    m_bound = math.isqrt(2 * max_a) + 2
    for n in range(4, m_bound + 1):
        if math.comb(n, 2) > max_a:
            break
        for k in range(2, n // 2 + 1):
            v = math.comb(n, k)
            if v > max_a:
                break
            by_val[v] = by_val.get(v, 0) + 1

    for a in range(2, max_a + 1):
        mult = 1 + by_val.get(a, 0)
        log2_a = a.bit_length() - 1
        if mult > log2_a:
            fail(f"Log2 upper bound failed at a={a}: mult={mult} > log2={log2_a}")
        # floor(log_3(a // 2)) using exact integer loop
        q = a // 2
        log3_q = 0
        p3 = 1
        while p3 * 3 <= q:
            p3 *= 3
            log3_q += 1
        if mult > 1 + log3_q:
            fail(f"1+log3(a/2) upper bound failed at a={a}: mult={mult} > {1 + log3_q}")


def check_prime_families(max_p_one: int = 500, max_p_two: int = 200, include_p3_bug: bool = False) -> None:
    for p in range(2, max_p_one + 1):
        if is_prime(p):
            rs = rep_set_exact(p)
            if rs != [p]:
                fail(f"Prime multiplicity-1 failed at p={p}: {rs}")

    start_p = 3 if include_p3_bug else 5
    for p in range(start_p, max_p_two + 1):
        if is_prime(p):
            a1 = math.comb(p, 2)
            rs1 = rep_set_exact(a1)
            if rs1 != [p, a1]:
                fail(f"Prime C(p,2) multiplicity-2 failed at p={p}: {rs1}")
            a2 = math.comb(p + 1, 2)
            rs2 = rep_set_exact(a2)
            if rs2 != [p + 1, a2]:
                fail(f"Prime C(p+1,2) multiplicity-2 failed at p={p}: {rs2}")


def check_lind_family(max_i: int = 60, exact_comb_max_i: int = 5, shift_n_bug: bool = False) -> None:
    fib = fib_table(2 * max_i + 5)
    for i in range(0, max_i + 1):
        # Cassini / Lind identities for all i >= 0
        lhs1 = fib[2 * i + 1] * fib[2 * i + 2]
        rhs1 = fib[2 * i] * fib[2 * i + 3] + 1
        if lhs1 != rhs1:
            fail(f"Lind identity 1 failed at i={i}: {lhs1} != {rhs1}")
        lhs2 = fib[2 * i + 1] * fib[2 * i + 3]
        rhs2 = fib[2 * i + 2] ** 2 + 1
        if lhs2 != rhs2:
            fail(f"Lind identity 2 failed at i={i}: {lhs2} != {rhs2}")

    prev_n = 0
    for i in range(1, max_i + 1):
        n = fib[2 * i + 2] * fib[2 * i + 3] - (1 if shift_n_bug else 0)
        k = fib[2 * i] * fib[2 * i + 3]
        if k < 1:
            fail(f"Lind k < 1 at i={i}")
        if 2 * k > n:
            fail(f"Lind 2k > n at i={i}")
        if 2 * (k + 1) > n - 1:
            fail(f"Lind 2(k+1) > n-1 at i={i}")
        # Algebraic equivalence for C(n, k) == C(n - 1, k + 1)
        if n * (k + 1) != (n - k) * (n - k - 1):
            fail(f"Lind binomial ratio failed at i={i}: n={n}, k={k}")
        if n <= prev_n:
            fail(f"Lind n_i not strictly increasing at i={i}")
        prev_n = n
        if i <= exact_comb_max_i:
            c1 = math.comb(n, k)
            c2 = math.comb(n - 1, k + 1)
            if c1 != c2:
                fail(f"Exact C(n,k) != C(n-1,k+1) at i={i}")
            if not (n - 1 < n < c1):
                fail(f"Row ordering n-1 < n < a_i failed at i={i}")
            if i == 1 and (n, k, c1) != (15, 5, 3003):
                fail(f"Lind i=1 expected (15, 5, 3003), got {(n, k, c1)}")
            if i == 2 and (n, k, c1) != (104, 39, 61218182743304701891431482520):
                fail(f"Lind i=2 mismatch: {(n, k, c1)}")


def run_self_test() -> None:
    planted = [
        ("wrong_3003_card=5", lambda: check_small_witnesses_and_minimality(limit_a=4000, wrong_3003_card=5)),
        ("false_central_binom_4^k", lambda: check_log_bounds(max_k=10, max_a=100, use_false_base=True)),
        ("false_prime_p=3_choose_2", lambda: check_prime_families(max_p_one=20, max_p_two=10, include_p3_bug=True)),
        ("false_lind_shifted_n", lambda: check_lind_family(max_i=5, exact_comb_max_i=2, shift_n_bug=True)),
    ]
    for name, fn in planted:
        caught = False
        try:
            fn()
        except SystemExit as exc:
            caught = True
            print(f"[self-test PASS] planted failure '{name}' caught: {exc}")
        if not caught:
            fail(f"Self-test FAILED: planted failure '{name}' was NOT caught!")
    print("SELF-TEST RESULT: ALL 4 PLANTED FAILURES CAUGHT")


def main() -> None:
    parser = argparse.ArgumentParser(description="Check-first verification for Erdős #849")
    parser.add_argument("--self-test", action="store_true", help="Run planted-failure self-tests")
    args = parser.parse_args()

    if args.self_test:
        run_self_test()
        return

    check_strict_monotonicity(60)
    print("[OK] strict row & column monotonicity verified for n <= 60")
    check_cutoff_reduction(5000)
    print("[OK] cutoff reduction verified for 0 <= a <= 5000")
    check_small_witnesses_and_minimality(30000)
    print("[OK] exact witnesses t=1..4, anti-monotonicity, and minimality of 3003 verified up to a <= 30000")
    check_log_bounds(100, 30000)
    print("[OK] Singmaster log2 and 1+log3(a/2) upper bounds verified for k <= 100 and a <= 30000")
    check_prime_families(500, 200)
    print("[OK] prime exact multiplicity-1 (p <= 500) and C(p,2), C(p+1,2) multiplicity-2 (5 <= p <= 200) verified")
    check_lind_family(60, 5)
    print("[OK] Lind infinite family & Cassini identities verified for i <= 60 (exact comb for i <= 5)")
    print("CHECK-FIRST RESULT: PASS")


if __name__ == "__main__":
    main()
