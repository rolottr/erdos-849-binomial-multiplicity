import Erdos849.SmallCases
import Erdos849.InfiniteFamilies

/-!
# Erdős Problem #849 — Non-Vacuity Witnesses and Sanity Checks

Provides concrete witnesses verifying non-vacuity of all hypotheses and exact
definitional alignment with `FormalConjectures/ErdosProblems/849.lean`.
-/

namespace Erdos849

/-- Definitional fidelity check: `repSet a` is definitionally equal to the exact set
appearing in `FormalConjectures/ErdosProblems/849.lean`. -/
theorem repSet_defeq_upstream (a : ℕ) :
    repSet a = {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ Nat.choose n k = a} := rfl

/-- Boundary sanity checks: `a = 0` and `a = 1` have empty half-triangle solution sets. -/
theorem witness_zero_ncard : (repSet 0).ncard = 0 := by
  rw [repSet_zero, Set.ncard_empty]

theorem witness_one_ncard : (repSet 1).ncard = 0 := by
  rw [repSet_one, Set.ncard_empty]

/-- Non-vacuity witness for `repSet_subset_cutoff` and `repSet_eq_finset` at `a = 3003, M = 78`. -/
theorem witness_cutoff_3003 : 2 ≤ 3003 ∧ 3003 < (78 + 1).choose 2 := by
  constructor
  · omega
  · rw [← fastChoose_eq_choose]; decide

/-- Non-vacuity witnesses for `repSet_prime`, `repSet_prime_choose_two`,
and `repSet_prime_succ_choose_two` at `p = 5`. -/
theorem witness_prime_five : repSet 5 = {5} ∧ (repSet 5).ncard = 1 :=
  ⟨repSet_prime (by decide), repSet_prime_ncard (by decide)⟩

theorem witness_prime_five_choose_two : repSet 10 = {5, 10} ∧ (repSet 10).ncard = 2 := by
  have h52 : (5 : ℕ).choose 2 = 10 := by decide
  simpa [h52] using
    (And.intro (repSet_prime_choose_two (p := 5) (by decide) (by omega))
               (repSet_prime_choose_two_ncard (p := 5) (by decide) (by omega)))

theorem witness_prime_five_succ_choose_two : repSet 15 = {6, 15} ∧ (repSet 15).ncard = 2 := by
  have h62 : (6 : ℕ).choose 2 = 15 := by decide
  simpa [h62] using
    (And.intro (repSet_prime_succ_choose_two (p := 5) (by decide) (by omega))
               (repSet_prime_succ_choose_two_ncard (p := 5) (by decide) (by omega)))

/-- Concrete values of Lind's family at `i = 1` (`3003`) and `i = 2` (`(104, 39)`). -/
theorem witness_lind_one : lindN 1 = 15 ∧ lindK 1 = 5 ∧ lindVal 1 = 3003 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold lindVal lindN lindK
  have h1 : Nat.fib 4 * Nat.fib 5 = 15 := by decide
  have h2 : Nat.fib 2 * Nat.fib 5 = 5 := by decide
  rw [h1, h2, ← fastChoose_eq_choose]
  decide

theorem witness_lind_two : lindN 2 = 104 ∧ lindK 2 = 39 := ⟨by decide, by decide⟩

/-- Non-vacuity witness for `erdos_849_le_four` at all four values `t = 1, 2, 3, 4`. -/
theorem witness_le_four_nonvacuous :
    (1 ≤ 1 ∧ 1 ≤ 4) ∧ (1 ≤ 2 ∧ 2 ≤ 4) ∧ (1 ≤ 3 ∧ 3 ≤ 4) ∧ (1 ≤ 4 ∧ 4 ≤ 4) := by
  omega

/-- Sanity check on Singmaster upper bounds at `a = 3003`. -/
theorem witness_log_bounds_3003 :
    (repSet 3003).ncard ≤ Nat.log 2 3003 ∧
    (repSet 3003).ncard ≤ 1 + Nat.log 3 (3003 / 2) :=
  ⟨repSet_ncard_le_log2 3003, repSet_ncard_le_one_add_log3 3003⟩

end Erdos849
