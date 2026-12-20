# Erdős Problem #849 — Lean 4 Partial Formalization and Bounded Collision Searches

Partial formalization and bounded computational study for [Erdős Problem #849](https://www.erdosproblems.com/849) (Singmaster's binomial-coefficient multiplicity problem), verified in Lean 4 (`v4.34.1`, Mathlib `v4.34.1`) with zero `sorry`, `admit`, `native_decide`, or custom axioms.

**Author:** Nicolas Fernando Martini (`nmartini.dev@gmail.com`)  
**Upstream target:** `google-deepmind/formal-conjectures` — `FormalConjectures/ErdosProblems/849.lean` at commit `e688457d92e4b8e29c5b1d9929df72c01d00191a`  
**Status:** Partial result (the general realization statement for $t \ge 5$ and Singmaster's conjecture remain open).

## What Is Proved in Lean 4

1. **Structural Foundations (`Erdos849.Basic`):** Strict monotonicity on rows (`choose_strictMono_half`) and columns (`choose_strictMono_row`), anti-monotonicity of representations (`pairSet_antitone_row`), exact finiteness (`repSet_subset_cutoff`, `repSet_eq_finset`, `repSet_finite`), and bijections equating row, pair, and column cardinalities (`repSet_ncard_eq_pairSet_ncard`, `repSet_ncard_eq_colSet_ncard`).
2. **Singmaster Logarithmic Upper Bounds (`Erdos849.UpperBound`):** `(repSet a).ncard ≤ Nat.log 2 a` and `(repSet a).ncard ≤ 1 + Nat.log 3 (a / 2)`.
3. **Exact Realization for $1 \le t \le 4$ and Minimality of $3003$ (`Erdos849.SmallCases`):** `erdos_849_le_four` matches the target set and conclusion of `FormalConjectures/ErdosProblems/849.lean` for $1 \le t \le 4$ (via $a \in \{2, 6, 120, 3003\}$); `ncard_le_three_of_lt_3003` proves $3003$ is the least integer with half-triangle multiplicity $\ge 4$.
4. **Infinite Families (`Erdos849.InfiniteFamilies`):** Infinitely many integers of exact multiplicity $1$ (`infinite_mult_eq_one`, primes $p$), exact multiplicity $2$ (`infinite_mult_eq_two`, $\binom{p}{2}$ and $\binom{p+1}{2}$ for primes $p \ge 5$), and multiplicity $\ge 3$ (`lind_choose_eq`, `lind_mult_ge_three`, `infinite_mult_ge_three`, Lind's Fibonacci family).
5. **Non-Vacuity Witnesses (`Erdos849.Witnesses`):** `repSet_defeq_upstream` plus nine concrete non-vacuity theorems (`witness_*`).

## Bounded Computational Results (Single-Program Searches)

Write $M(a)$ for the half-triangle multiplicity $|\{n : \exists k \ge 1,\; 2k \le n,\; \binom{n}{k} = a\}|$. All bounds below come from our single-program C/Python scripts (`search/`, `logs/`) and are computational evidence conditional on those logged runs:

- **Exact `u128` multi-column min-heap (`search/search_849_heap.c`, `logs/heap_k4_1e34.log`, `logs/heap_k5_1e37.log`):**
  - $k_{\min} = 4$, $a \le 10^{34}$: 718,121,437 entries popped (through column 58); $3003$ is the unique value with $M(a) \ge 4$ in this range.
  - $k_{\min} = 5$, $a \le 10^{37}$: 70,755,921 entries popped (through column 63); no value with $M(a) \ge 5$ exists for $a \le 10^{37}$.
- **Exact small-degree offset scan (`search/search_849_de.c`, `logs/de_search.log`):** Positive offsets $(d, e)$ with $d + e \in \{3, 4, 5\}$ scanned exhaustively in exact `u128` arithmetic through rows $10^8$, $2 \cdot 10^7$, and $5 \cdot 10^6$ respectively; sole hit is $\binom{6}{1} = \binom{4}{2}$.
- **Lucas-theorem root sieve on Lind's family (`search/search_849_lind.py`):** Excludes collisions in columns $r = 2,\dots,16$ for Lind indices $i = 2,\dots,28$ (405 pairs; moduli $< 3.317 \times 10^{24}$ covered by Sorenson–Webster 13-base deterministic Miller–Rabin through base 41).

## What Is Not Claimed

- General realization for $t \ge 5$ and Singmaster's bounded-multiplicity conjecture remain open.
- **Uniqueness of $3003$ above $10^{34}$ is not claimed:** the $a \le 10^{37}$ run uses $k_{\min} = 5$, so a value with $M(a) = 4$ using only columns $1$–$4$ would escape it.
- Higher-degree offset scans ($d + e > 5$ in `search_849_de.c`) use floating-point log bracketing; completeness is not formally certified and is not claimed.
- The Lind index $i = 2..40$ run (`logs/lind_sieve_i40_r16.log`) uses 20-base Miller–Rabin without Lucas primality tests or certificates; above $i = 29$ ($n_i - k_i > 3.317 \times 10^{24}$) those exclusions are probabilistic only, and columns outside $2..16$ are untested.
- No kernel `--bridge` import against the upstream `formal-conjectures` repository is bundled; statement alignment was checked by independent blind review.

## Prior Work & Credits

This repository formalizes classical results in Lean 4 alongside bounded computations; it makes no priority claim on Lind's family or the classical $3003$ example:

- Singmaster (1971), Lind (1968), Abbott–Erdős–Hanson (1974), Kane (2007).
- [OEIS A003015](https://oeis.org/A003015) and [OEIS A003016](https://oeis.org/A003016).
- `erdosproblemaday.com` report for #849 (2026-07-27), checking $\binom{n}{2}$ for $4 \le n \le 10^{32}$ (note that the heap here bounds the coefficient $a$ across all columns rather than a triangular-number row parameter).
- `google-deepmind/formal-conjectures` issue #975 and closed PR #2963 (which addressed `variants.known_result`).

## Verification

Requires `elan` (toolchain pinned in `lean-toolchain`) and Python 3:

```bash
bash verify.sh
```

`verify.sh` runs `scripts/lean_gate.py` (source scan, `lake build Erdos849.Main`, `lake-manifest.json` pin check, `leanchecker` replay of all 6 modules, and out-of-band axiom audit on all 36 listed theorems including `choose_strictMono_row` and all `witness_*` declarations) followed by `checks/849_check.py` and `search/search_849_lind.py --self-test`.

Licensed under Apache-2.0 (`LICENSE`). See `NOTICE` and `CITATION.cff`.
