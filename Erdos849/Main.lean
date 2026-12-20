import Erdos849.Basic
import Erdos849.UpperBound
import Erdos849.SmallCases
import Erdos849.InfiniteFamilies
import Erdos849.Witnesses

/-!
# Erdős Problem #849 — Main Module

Collects all formally verified partial results on Erdős Problem #849
(Singmaster's binomial-coefficient multiplicity realization problem):

1. **Structural Foundations (`Erdos849.Basic`):**
   - `Erdos849.choose_strictMono_half`: strict row monotonicity on `[0, n/2]`
   - `Erdos849.choose_strictMono_row`: strict column monotonicity for `k ≥ 1`
   - `Erdos849.pairSet_antitone_row`: strict anti-monotonicity (`k₁ < k₂ → n₂ < n₁`)
   - `Erdos849.repSet_ncard_eq_pairSet_ncard` & `Erdos849.repSet_ncard_eq_colSet_ncard`
   - `Erdos849.repSet_subset_cutoff`, `Erdos849.repSet_eq_finset`, `Erdos849.repSet_finite`
2. **Singmaster Logarithmic Upper Bounds (`Erdos849.UpperBound`):**
   - `Erdos849.repSet_ncard_le_log2`: `(repSet a).ncard ≤ Nat.log 2 a`
   - `Erdos849.repSet_ncard_le_one_add_log3`: `(repSet a).ncard ≤ 1 + Nat.log 3 (a / 2)`
3. **Exact Realization for `1 ≤ t ≤ 4` and Minimality of `3003` (`Erdos849.SmallCases`):**
   - `Erdos849.erdos_849_le_four` (matching the target set and conclusion of `FormalConjectures/ErdosProblems/849.lean` for `1 ≤ t ≤ 4`; general `t` remains open)
   - `Erdos849.repSet_two`, `repSet_six`, `repSet_120`, `repSet_3003` (exact set equalities)
   - `Erdos849.ncard_le_three_of_lt_3003`: `3003` is the smallest integer of multiplicity `≥ 4`
4. **Infinite Families (`Erdos849.InfiniteFamilies`):**
   - `Erdos849.infinite_mult_eq_one` (exact multiplicity `= 1`, via all primes `p`)
   - `Erdos849.infinite_mult_eq_two` (exact multiplicity `= 2`, via `C(p, 2)` and `C(p + 1, 2)` for primes `p ≥ 5`)
   - `Erdos849.lind_choose_eq` & `Erdos849.infinite_mult_ge_three` (Lind's Fibonacci infinite family giving multiplicity `≥ 3`)
5. **Non-Vacuity & Upstream Alignment Witnesses (`Erdos849.Witnesses`):**
   - `Erdos849.repSet_defeq_upstream` and concrete witnesses for every theorem family.
-/
