#!/usr/bin/env python3
"""Exact Lucas-theorem + polynomial-root sieve on Lind's infinite family a_i = C(n_i, k_i).

For Lind's family:
  n_i = F_{2i+2} * F_{2i+3},  k_i = F_{2i} * F_{2i+3},  a_i = C(n_i, k_i) = C(n_i - 1, k_i + 1).

Key exact theorem (Lucas's theorem):
  For any prime p in (n_i / 2, n_i - k_i], letting delta = (n_i - k_i) - p >= 0:
    n_i = 1 * p + (k_i + delta)  with  0 <= k_i + delta < p,
    k_i = 0 * p + k_i            with  0 <= k_i < p,
  so C(n_i, k_i) == C(k_i + delta, delta) (mod p) EXACTLY!

If a_i = C(m, r) for some integer m >= 2*r (with r < p), then the polynomial
  f_r(x) = x*(x-1)*...*(x-r+1) - r! * a_i
MUST have a root in F_p, i.e., deg(gcd(x^p - x, f_r(x))) >= 1 in F_p[x].
If gcd(x^p - x, f_r(x)) == 1 for ANY single prime p in (n_i / 2, n_i - k_i],
then a_i != C(m, r) for ALL integers m is RIGOROUSLY PROVED!
"""

from __future__ import annotations

import argparse
import math
import time


def fail(msg: str) -> None:
    raise SystemExit(f"LIND CHECK FAILED: {msg}")


def fib_table(limit: int) -> list[int]:
    f = [0, 1]
    while len(f) <= limit:
        f.append(f[-1] + f[-2])
    return f


DET_13_BASE_LIMIT = 3317044064679887385961981  # Sorenson-Webster 13-base (primes <= 41) deterministic bound


def is_probable_prime_det(n: int) -> bool:
    """20-base Miller-Rabin (prime bases 2..71; no Lucas primality test).
    Deterministic for n < 3,317,044,064,679,887,385,961,981 via the first 13 prime
    bases <= 41 (Sorenson-Webster, 2015); probabilistic above that bound (including
    the largest moduli at Lind index i = 40, where n_i - k_i > 3e33)."""
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # First 13 prime bases (<= 41) cover < 3.317e24 deterministically; 7 extra bases added above.
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
    for a in bases:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        composite = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                composite = False
                break
        if composite:
            return False
    return True


def choose_mod_prime(n: int, k: int, p: int) -> int:
    """Exact C(n, k) mod p for 0 <= k <= n < p."""
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for j in range(1, k + 1):
        num = (num * ((n - k + j) % p)) % p
        den = (den * j) % p
    return (num * pow(den, p - 2, p)) % p


def lind_a_mod_prime(n_i: int, k_i: int, p: int) -> int:
    """Compute a_i = C(n_i, k_i) mod p via Lucas's theorem for prime p in (n_i // 2, n_i - k_i]."""
    if not (n_i // 2 < p <= n_i - k_i):
        fail(f"Prime p={p} out of valid range ({n_i // 2}, {n_i - k_i}]")
    delta = (n_i - k_i) - p
    return choose_mod_prime(k_i + delta, delta, p)


# --- Exact polynomial arithmetic over F_p[x] (ascending coefficient lists, trimmed) ---

def poly_trim(a: list[int], p: int) -> list[int]:
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                res[i + j] = (res[i + j] + ca * cb) % p
    return poly_trim(res, p)


def poly_mod(a: list[int], b: list[int], p: int) -> list[int]:
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    if not b:
        fail("Division by zero polynomial")
    db = len(b) - 1
    inv_lb = pow(b[-1], p - 2, p)
    while len(a) - 1 >= db and a:
        shift = len(a) - 1 - db
        coef = (a[-1] * inv_lb) % p
        for i in range(db + 1):
            a[shift + i] = (a[shift + i] - coef * b[i]) % p
        while a and a[-1] == 0:
            a.pop()
    return a


def poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b:
        a, b = b, poly_mod(a, b, p)
    return a


def poly_powmod_x(exp: int, mod_poly: list[int], p: int) -> list[int]:
    """Compute x^exp mod mod_poly in F_p[x]."""
    res = [1]
    base = poly_mod([0, 1], mod_poly, p)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, base, p), mod_poly, p)
        base = poly_mod(poly_mul(base, base, p), mod_poly, p)
        e >>= 1
    return res


def falling_fact_poly(r: int, p: int) -> list[int]:
    """Return x*(x-1)*...*(x-r+1) in F_p[x]."""
    poly = [1]
    for j in range(r):
        poly = poly_mul(poly, [(-j) % p, 1], p)
    return poly


def has_root_mod_p_for_col_r(a_mod_p: int, r: int, p: int) -> bool:
    """Exact test: does C(m, r) == a_mod_p (mod p) have a solution m in F_p? (Requires p > r.)"""
    if r == 2:
        # m(m-1)/2 == a  <=>  (2m-1)^2 == 8a + 1 (mod p)
        disc = (8 * a_mod_p + 1) % p
        if disc == 0:
            return True
        return pow(disc, (p - 1) // 2, p) == 1
    if r == 4:
        # Necessary condition: 24a + 1 == (m^2 - 3m + 1)^2 (mod p)
        disc = (24 * a_mod_p + 1) % p
        if disc != 0 and pow(disc, (p - 1) // 2, p) != 1:
            return False
    # Exact check via gcd(x^p - x, falling_fact(x, r) - r! * a_mod_p)
    rf = 1
    for j in range(2, r + 1):
        rf = (rf * j) % p
    f = falling_fact_poly(r, p)
    f[0] = (f[0] - rf * a_mod_p) % p
    f = poly_trim(f, p)
    # x^p - x mod f
    xp = poly_powmod_x(p, f, p)
    # subtract x
    while len(xp) < 2:
        xp.append(0)
    xp[1] = (xp[1] - 1) % p
    xp = poly_trim(xp, p)
    g = poly_gcd(xp, f, p)
    return len(g) - 1 >= 1


def find_primes_below(hi: int, lo_exclusive: int, count: int) -> list[int]:
    primes = []
    cand = hi if hi % 2 == 1 else hi - 1
    while cand > lo_exclusive and len(primes) < count:
        if is_probable_prime_det(cand):
            primes.append(cand)
        cand -= 2
    return primes


def find_primes_above(lo_exclusive: int, count: int) -> list[int]:
    primes = []
    cand = lo_exclusive + 1
    if cand % 2 == 0:
        cand += 1
    while len(primes) < count:
        if is_probable_prime_det(cand):
            primes.append(cand)
        cand += 2
    return primes


def run_self_test() -> None:
    fib = fib_table(20)
    # 1. Verify Lucas formula matches exact C(n_i, k_i) mod p for i = 2, 3!
    for i in (2, 3):
        n_i = fib[2 * i + 2] * fib[2 * i + 3]
        k_i = fib[2 * i] * fib[2 * i + 3]
        exact_a = math.comb(n_i, k_i)
        primes = find_primes_below(n_i - k_i, n_i // 2, 5)
        if len(primes) < 3:
            fail(f"Too few primes for i={i}")
        for p in primes:
            got = lind_a_mod_prime(n_i, k_i, p)
            exp = exact_a % p
            if got != exp:
                fail(f"Lucas mismatch at i={i}, p={p}: got {got}, exp {exp}")

    # 2. Verify has_root_mod_p_for_col_r catches known hits (3003=C(78,2), 120=C(10,3), 210=C(10,4), 11628=C(19,5))
    for val, r in [(3003, 2), (120, 3), (210, 4), (11628, 5), (24310, 8)]:
        for p in (29, 31, 37, 41, 43, 47):
            if not has_root_mod_p_for_col_r(val % p, r, p):
                fail(f"False negative: val={val}, r={r}, p={p}")

    # 3. Verify planted non-hit: 3003 is NOT C(m, 3) (must be eliminated by some prime <= 100)
    eliminated = False
    for p in (11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        if not has_root_mod_p_for_col_r(3003 % p, 3, p):
            eliminated = True
            break
    if not eliminated:
        fail("Self-test failed: 3003 was not eliminated as C(m, 3)")

    print("SELF-TEST PASS: Lucas formula verified against exact C(n_2,k_2), C(n_3,k_3) and root-sieve verified.")


def main() -> None:
    parser = argparse.ArgumentParser(description="Exact Lucas-theorem sieve on Lind's family")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--max-i", type=int, default=28, help="Max Lind index i (i<=28 uses 100%% deterministic MR)")
    parser.add_argument("--max-r", type=int, default=12, help="Max target column r to test")
    parser.add_argument("--primes-per-i", type=int, default=20, help="Max primes in (n_i/2, n_i-k_i] to test per i")
    args = parser.parse_args()

    if args.self_test:
        run_self_test()
        return

    t0 = time.monotonic()
    fib = fib_table(2 * args.max_i + 5)
    survivors = []
    det_eliminated = 0
    mr20_eliminated = 0
    total_pairs = 0

    for i in range(2, args.max_i + 1):
        n_i = fib[2 * i + 2] * fib[2 * i + 3]
        k_i = fib[2 * i] * fib[2 * i + 3]
        primes = find_primes_below(n_i - k_i, n_i // 2, args.primes_per_i)
        if not primes:
            fail(f"No primes found in ({n_i // 2}, {n_i - k_i}] for i={i}")
        a_mods = [(p, lind_a_mod_prime(n_i, k_i, p)) for p in primes]
        # For small n_i (e.g. i = 2 where n_2 = 104 has only 3 primes in (52, 65]),
        # supplement with primes p > n_i using exact C(n_i, k_i) mod p.
        if len(a_mods) < args.primes_per_i and n_i <= 10000:
            extra = find_primes_above(n_i, args.primes_per_i - len(a_mods))
            for p in extra:
                a_mods.append((p, choose_mod_prime(n_i, k_i, p)))

        for r in range(2, args.max_r + 1):
            if r == k_i or r == k_i + 1:
                continue
            total_pairs += 1
            witness_p = None
            for p, amod in a_mods:
                if p <= r:
                    continue
                if not has_root_mod_p_for_col_r(amod, r, p):
                    witness_p = p
                    break
            if witness_p is not None:
                if witness_p < DET_13_BASE_LIMIT:
                    det_eliminated += 1
                else:
                    mr20_eliminated += 1
            else:
                survivors.append((i, r, n_i, k_i))
                print(f"SURVIVOR i={i} r={r} n_i={n_i} k_i={k_i} (passed all {len(a_mods)} primes!)")

    elapsed = time.monotonic() - t0
    print(f"DONE_LIND i=2..{args.max_i} r=2..{args.max_r} pairs={total_pairs} "
          f"det_eliminated={det_eliminated} mr20_eliminated={mr20_eliminated} "
          f"survivors={len(survivors)} elapsed={elapsed:.3f}s")
    if survivors:
        print("SURVIVORS:", survivors)


if __name__ == "__main__":
    main()
