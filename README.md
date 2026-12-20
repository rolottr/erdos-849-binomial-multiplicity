# Erdős #849 · Known binomial multiplicities in Lean

**Scope correction, 20 December 2026.** As [review ks2v5z](https://erdosproblemaday.com/submission/ks2v5z) observes, these are classical partial results. The contribution is a Lean formalization, now with an explicit bridge to the Formal Conjectures row set. The December review independently enumerated coefficients through $10^{12}$. The larger searches below are exploratory.

For [Erdős #849](https://www.erdosproblems.com/849) we count **distinct rows** $n$ admitting $1 ≤ k$ and $2k ≤ n$ with $\binom{n}{k}=a$. Write $M(a)$ for this count. Symmetric positions count once and the outside edges are excluded. For example, $M(3003)=4$ from rows 14, 15, 78 and 3003.

## What Is Proved in Lean 4

1. **Structural Foundations (`Erdos849.Basic`):** Strict monotonicity on rows (`choose_strictMono_half`) and columns (`choose_strictMono_row`), anti-monotonicity of representations (`pairSet_antitone_row`), exact finiteness (`repSet_subset_cutoff`, `repSet_eq_finset`, `repSet_finite`), and bijections equating row, pair, and column cardinalities (`repSet_ncard_eq_pairSet_ncard`, `repSet_ncard_eq_colSet_ncard`).
2. **Elementary Logarithmic Upper Bounds (`Erdos849.UpperBound`):** `(repSet a).ncard ≤ Nat.log 2 a` and `(repSet a).ncard ≤ 1 + Nat.log 3 (a / 2)`.
3. **Exact Realization for $1 \le t \le 4$ and Minimality of $3003$ (`Erdos849.SmallCases`):** `erdos_849_le_four` matches the target set and conclusion of `FormalConjectures/ErdosProblems/849.lean` for $1 \le t \le 4$ (via $a \in \{2, 6, 120, 3003\}$); `ncard_le_three_of_lt_3003` proves $3003$ is the least integer with half-triangle multiplicity $\ge 4$.
4. **Infinite Families (`Erdos849.InfiniteFamilies`):** Infinitely many integers of exact multiplicity $1$ (`infinite_mult_eq_one`, primes $p$), exact multiplicity $2$ (`infinite_mult_eq_two`, $\binom{p}{2}$ and $\binom{p+1}{2}$ for primes $p \ge 5$), and multiplicity $\ge 3$ (`lind_choose_eq`, `lind_mult_ge_three`, `infinite_mult_ge_three`, the Lind–Singmaster Fibonacci family).
5. **Non-Vacuity Witnesses (`Erdos849.Witnesses`):** `repSet_defeq_upstream` plus nine concrete non-vacuity theorems (`witness_*`).

## Formal Conjectures bridge

[`Erdos849/Bridge.lean`](Erdos849/Bridge.lean) names the set expression from `Erdos849.erdos_849` in the namespace `Erdos849.FC`. Here `open Nat` has the same effect as upstream.

```lean
def rows (a : ℕ) : Set ℕ :=
  {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a}

theorem rows_eq (a : ℕ) : rows a = Erdos849.repSet a := rfl

theorem realize (t : ℕ) (ht : 1 ≤ t) (h4 : t ≤ 4) :
    ∃ a : ℕ, (rows a).ncard = t :=
  Erdos849.erdos_849_le_four t ht h4
```

The same module transfers both natural-number logarithmic bounds, the count at 3003 and its minimality, and the three infinite families. The third family has multiplicity **at least** three. Finiteness of every row set follows from `repSet_finite`.

## What is not claimed

Realization for $t ≥ 5$ remains open. Neither the general realization question nor Singmaster's separate bounded-multiplicity conjecture is settled. We claim no mathematical priority or exhaustive bound from the search logs.

## Prior work checked 20 December 2026

- Singmaster (1971) gave logarithmic bounds. [Abbott, Erdős and Hanson (1974)](https://combinatorica.hu/~p_erdos/1974-23.pdf) discuss stronger estimates and the classical 3003 example in the full triangle. Kane (2007) further studied upper bounds.
- [Lind (1968)](https://www.fq.math.ca/Scanned/6-3/lind.pdf) and [Singmaster (1975)](https://www.fq.math.ca/Scanned/13-4/singmaster.pdf) give the Fibonacci construction. See also [A003015](https://oeis.org/A003015) and [A003016](https://oeis.org/A003016).
- The [July tracker report](https://erdosproblemaday.com/report/849) discusses Blokhuis, Brouwer and de Weger's work on collisions and checks triangular-number collisions with columns 7 and 9 through 107 up to a triangular row cutoff of $10^{32}$. Our heap uses a coefficient cutoff. The closed, unmerged [FC PR 2963](https://github.com/google-deepmind/formal-conjectures/pull/2963) addressed a known-result variant.

## Exploratory searches

The [December review](https://erdosproblemaday.com/submission/ks2v5z) found only 3003 with $M(a) ≥ 4$ through $a ≤ 10^{12}$. It did not rerun our two large heap scans, offset scan or full Lucas sieve. These single-program logs depend on the implementations, arithmetic and execution environment. None is used by Lean.

| Heap run | Entries popped | Observation in the log |
| --- | ---: | --- |
| [Columns from 4, $a ≤ 10^{34}$](logs/heap_k4_1e34.log) | 718,121,437 | Only 3003 reported with $M(a) ≥ 4$ |
| [Columns from 5, $a ≤ 10^{37}$](logs/heap_k5_1e37.log) | 70,755,921 | No hit with $M(a) ≥ 5$ |

The verification script does not compile or test the C heap program. In that program the lower columns are tested separately against heap values. Each fixed column contributes at most one row, so a value with multiplicity at least five must appear in some column at least five. The second run can miss a multiplicity-four value confined to columns 1–4. It does not extend the first observation to $10^{37}$. To repeat the two exploratory runs on a compiler with unsigned 128-bit support, compare the HIT lines and counts, ignoring elapsed time.

```sh
cc -O3 search/search_849_heap.c -lm -o /tmp/heap849
/tmp/heap849 --self-test
/tmp/heap849 4 34 3
/tmp/heap849 5 37 3
```

The [offset scan](logs/de_search.log) reports one hit for positive offsets with $d+e=3,4,5$ (row limits $10^8$, $2 \cdot 10^7$, $5 \cdot 10^6$ respectively), $\binom61=\binom42$. Higher degrees use floating-point bracketing. The [Lucas sieve](logs/lind_sieve_i28_r16.log) reports exclusions for Lind indices 2–28 and columns 2–16. Beyond the deterministic primality range, the extended run depends on probable primes.

## How to verify

Use Python 3.10+ and elan. On a new machine, `lake exe cache get` can fetch prebuilt Mathlib dependencies before the check. Lean and Mathlib are pinned to v4.34.1. From a clean checkout run

```sh
bash verify.sh
```

This builds the root and bridge, checks dependency pins, replays local modules, audits the named theorems including all transfers, and runs the Python checks and Lind sieve self-test. Look for `RESULT: PASS` and exit code 0. For a fresh replay including dependencies run `lake env leanchecker --fresh Erdos849` after verification.

Compare the excerpt with the [pinned Apache-2.0 source](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/ErdosProblems/849.lean) using the following optional check.

```sh
curl -fsSL https://raw.githubusercontent.com/google-deepmind/formal-conjectures/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/ErdosProblems/849.lean -o /tmp/fc849.lean
echo '8e2de93a91159134e249e35b16367ab92ede9f159ad74a90506b58839d5138ba  /tmp/fc849.lean' | shasum -a 256 -c -
grep -F "{n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a}" /tmp/fc849.lean Erdos849/Bridge.lean
```

The source comparison above checks the extraction. Lean checks the definitional equality and partial transfers. The gate log reports `INFO statement fidelity: not kernel-checked (no --bridge)` for the unrestricted question. The gate's `--bridge-target` mode would require a matching upstream theorem. The upstream question is unrestricted, so we audit the transfer declarations individually.

**Evidence** · `checked_by: lean` · **locally restricted range 1 ≤ t ≤ 4** (upstream asks the unrestricted question) · `novelty: known-proof-formalization`. The companion searches remain outside this assessment. The dated search covered the tracker, community database, Formal Conjectures, GitHub, Palomar, arXiv, Zenodo and OEIS. The optional general web-search hook was unconfigured.

## AI involvement

Nicolas Fernando Martini (rolottr) is the author. Gemini Neon worked on the original project and Codex gpt-6.3-astra reviewed it. GLM 5.4 also checked the original statements. Codex gpt-6.3-astra prepared these corrections and bridges. Gemini 4 Neon High translated the Lean statements back into English without the proofs. A separate Gemini 4 Neon High review compared the Lean transfers with the pinned text and checked the wording. GLM 5.4 gave a provisional assessment of the transfers. No human mathematical review is claimed.

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE) for attribution and extraction details.
