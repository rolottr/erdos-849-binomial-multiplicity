import Erdos849.UpperBound

/-!
# Erdős Problem #849 — Exact Small Realizations (`t ∈ {1, 2, 3, 4}`) and Minimality of `3003`

Proves:
  * A kernel-fast multiplicative binomial evaluator `fastChoose` equal to `Nat.choose`
    (no `native_decide`, no exponential Pascal recursion in the kernel).
  * Exact half-triangle solution sets and cardinalities:
      - `repSet 2 = {2}`, `(repSet 2).ncard = 1`
      - `repSet 6 = {4, 6}`, `(repSet 6).ncard = 2`
      - `repSet 120 = {10, 16, 120}`, `(repSet 120).ncard = 3`
      - `repSet 3003 = {14, 15, 78, 3003}`, `(repSet 3003).ncard = 4`
  * Bounded exact realization theorem matching `upstream_849.lean`:
      `erdos_849_le_four : ∀ t, 1 ≤ t → t ≤ 4 → ∃ a, {n | ∃ k ≥ 1, 2 * k ≤ n ∧ n.choose k = a}.ncard = t`
  * Minimality of `3003`:
      `ncard_le_three_of_lt_3003 : ∀ a < 3003, (repSet a).ncard ≤ 3`
-/

namespace Erdos849

/-! ### Kernel-Fast Binomial Evaluator -/

/-- Multiplicative `O(k)` binomial evaluator for fast kernel reduction without `native_decide`. -/
def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => fastChoose n k * (n - k) / (k + 1)

theorem fastChoose_eq_choose (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ m ih =>
    simp only [fastChoose, ih]
    have h := Nat.choose_succ_right_eq n m
    rw [← h, Nat.mul_div_cancel _ (Nat.succ_pos m)]

/-! ### Column-Bracket Elimination Helpers -/

/-- If `m.choose k < a < (m + 1).choose k`, then `a` does not appear in column `k`. -/
theorem no_row_in_col_of_bracket {a k m : ℕ}
    (hlo : m.choose k < a) (hhi : a < (m + 1).choose k) :
    ∀ n : ℕ, n.choose k ≠ a := by
  intro n hch
  by_cases hle : n ≤ m
  · have := Nat.choose_le_choose k hle
    omega
  · push Not at hle
    have := Nat.choose_le_choose k (show m + 1 ≤ n by omega)
    omega

/-- If `a < (2 * K).choose K`, then no representation `(n, k)` of `a` with `2 * k ≤ n` has `k ≥ K`. -/
theorem col_lt_of_lt_centralBinom {a K n k : ℕ} (h2k : 2 * k ≤ n) (hch : n.choose k = a)
    (hK : a < (2 * K).choose K) : k < K := by
  by_contra hge
  push Not at hge
  have h1 : (2 * K).choose K ≤ (2 * k).choose k := centralBinom_mono hge
  have h2 : (2 * k).choose k ≤ n.choose k := Nat.choose_le_choose k h2k
  omega

/-- Concrete binomial values proved cleanly via `fastChoose`. -/
private theorem choose_4_2 : (4 : ℕ).choose 2 = 6 := by rw [← fastChoose_eq_choose]; decide
private theorem choose_6_3 : (6 : ℕ).choose 3 = 20 := by rw [← fastChoose_eq_choose]; decide
private theorem choose_8_4 : (8 : ℕ).choose 4 = 70 := by rw [← fastChoose_eq_choose]; decide
private theorem choose_10_3 : (10 : ℕ).choose 3 = 120 := by rw [← fastChoose_eq_choose]; decide
private theorem choose_10_5 : (10 : ℕ).choose 5 = 252 := by rw [← fastChoose_eq_choose]; decide
private theorem choose_14_6 : (14 : ℕ).choose 6 = 3003 := by rw [← fastChoose_eq_choose]; decide
private theorem choose_14_7 : (14 : ℕ).choose 7 = 3432 := by rw [← fastChoose_eq_choose]; decide
private theorem choose_15_5 : (15 : ℕ).choose 5 = 3003 := by rw [← fastChoose_eq_choose]; decide
private theorem choose_16_2 : (16 : ℕ).choose 2 = 120 := by rw [← fastChoose_eq_choose]; decide
private theorem choose_17_4 : (17 : ℕ).choose 4 = 2380 := by rw [← fastChoose_eq_choose]; decide
private theorem choose_18_4 : (18 : ℕ).choose 4 = 3060 := by rw [← fastChoose_eq_choose]; decide
private theorem choose_27_3 : (27 : ℕ).choose 3 = 2925 := by rw [← fastChoose_eq_choose]; decide
private theorem choose_28_3 : (28 : ℕ).choose 3 = 3276 := by rw [← fastChoose_eq_choose]; decide
private theorem choose_78_2 : (78 : ℕ).choose 2 = 3003 := by rw [← fastChoose_eq_choose]; decide
private theorem choose_9_4 : (9 : ℕ).choose 4 = 126 := by rw [← fastChoose_eq_choose]; decide

/-! ### Exact Witnesses for `t = 1, 2, 3, 4` -/

theorem repSet_two : repSet 2 = {2} := by
  ext n
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, h2k, hch⟩
    have hk2 : k < 2 := col_lt_of_lt_centralBinom h2k hch (by rw [choose_4_2]; omega)
    have hk1 : k = 1 := by omega
    subst hk1
    rw [Nat.choose_one_right] at hch
    exact hch
  · rintro rfl
    exact mem_repSet_self (by omega)

theorem repSet_two_ncard : (repSet 2).ncard = 1 := by
  rw [repSet_two, Set.ncard_singleton]

theorem repSet_six : repSet 6 = {4, 6} := by
  ext n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, h2k, hch⟩
    have hk3 : k < 3 := col_lt_of_lt_centralBinom h2k hch (by rw [choose_6_3]; omega)
    interval_cases k
    · right; rw [Nat.choose_one_right] at hch; exact hch
    · left; exact choose_eq_of_col_eq (by omega) (by omega) (by omega) (hch.trans choose_4_2.symm)
  · rintro (rfl | rfl)
    · exact ⟨2, by omega, by omega, choose_4_2⟩
    · exact mem_repSet_self (by omega)

theorem repSet_six_ncard : (repSet 6).ncard = 2 := by
  rw [repSet_six]
  have h : ({4, 6} : Set ℕ) = (({4, 6} : Finset ℕ) : Set ℕ) := by simp
  rw [h, Set.ncard_coe_finset]
  decide

theorem repSet_120 : repSet 120 = {10, 16, 120} := by
  ext n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, h2k, hch⟩
    have hk5 : k < 5 := col_lt_of_lt_centralBinom h2k hch (by rw [choose_10_5]; omega)
    interval_cases k
    · right; right; rw [Nat.choose_one_right] at hch; exact hch
    · right; left
      exact choose_eq_of_col_eq (by omega) (by omega) (by omega) (hch.trans choose_16_2.symm)
    · left
      exact choose_eq_of_col_eq (by omega) (by omega) (by omega) (hch.trans choose_10_3.symm)
    · exfalso
      exact no_row_in_col_of_bracket (a := 120) (k := 4) (m := 8)
        (by rw [choose_8_4]; omega) (by rw [choose_9_4]; omega) n hch
  · rintro (rfl | rfl | rfl)
    · exact ⟨3, by omega, by omega, choose_10_3⟩
    · exact ⟨2, by omega, by omega, choose_16_2⟩
    · exact mem_repSet_self (by omega)

theorem repSet_120_ncard : (repSet 120).ncard = 3 := by
  rw [repSet_120]
  have h : ({10, 16, 120} : Set ℕ) = (({10, 16, 120} : Finset ℕ) : Set ℕ) := by simp
  rw [h, Set.ncard_coe_finset]
  decide

theorem repSet_3003 : repSet 3003 = {14, 15, 78, 3003} := by
  ext n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, h2k, hch⟩
    have hk7 : k < 7 := col_lt_of_lt_centralBinom h2k hch (by rw [choose_14_7]; omega)
    interval_cases k
    · right; right; right; rw [Nat.choose_one_right] at hch; exact hch
    · right; right; left
      exact choose_eq_of_col_eq (by omega) (by omega) (by omega) (hch.trans choose_78_2.symm)
    · exfalso
      exact no_row_in_col_of_bracket (a := 3003) (k := 3) (m := 27)
        (by rw [choose_27_3]; omega) (by rw [choose_28_3]; omega) n hch
    · exfalso
      exact no_row_in_col_of_bracket (a := 3003) (k := 4) (m := 17)
        (by rw [choose_17_4]; omega) (by rw [choose_18_4]; omega) n hch
    · right; left
      exact choose_eq_of_col_eq (by omega) (by omega) (by omega) (hch.trans choose_15_5.symm)
    · left
      exact choose_eq_of_col_eq (by omega) (by omega) (by omega) (hch.trans choose_14_6.symm)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨6, by omega, by omega, choose_14_6⟩
    · exact ⟨5, by omega, by omega, choose_15_5⟩
    · exact ⟨2, by omega, by omega, choose_78_2⟩
    · exact mem_repSet_self (by omega)

theorem repSet_3003_ncard : (repSet 3003).ncard = 4 := by
  rw [repSet_3003]
  have h : ({14, 15, 78, 3003} : Set ℕ) = (({14, 15, 78, 3003} : Finset ℕ) : Set ℕ) := by simp
  rw [h, Set.ncard_coe_finset]
  decide

/-- Bounded exact realization theorem for Erdős Problem #849 (`1 ≤ t ≤ 4`),
written with the exact set expression from `FormalConjectures/ErdosProblems/849.lean`. -/
theorem erdos_849_le_four (t : ℕ) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) :
    ∃ a : ℕ, {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ Nat.choose n k = a}.ncard = t := by
  interval_cases t
  · exact ⟨2, repSet_two_ncard⟩
  · exact ⟨6, repSet_six_ncard⟩
  · exact ⟨120, repSet_120_ncard⟩
  · exact ⟨3003, repSet_3003_ncard⟩

/-! ### Minimality of `3003` among Multiplicity-4 Numbers -/

private def col3Below3003 : Finset ℕ := (Finset.Icc 6 27).image (fun n => fastChoose n 3)
private def col4Below3003 : Finset ℕ := (Finset.Icc 8 17).image (fun n => fastChoose n 4)
private def col5Below3003 : Finset ℕ := (Finset.Icc 10 14).image (fun n => fastChoose n 5)
private def col6Below3003 : Finset ℕ := (Finset.Icc 12 13).image (fun n => fastChoose n 6)

private theorem disjoint_col3_col4 : Disjoint col3Below3003 col4Below3003 := by decide
private theorem disjoint_col3_col5 : Disjoint col3Below3003 col5Below3003 := by decide
private theorem disjoint_col3_col6 : Disjoint col3Below3003 col6Below3003 := by decide
private theorem disjoint_col4_col5 : Disjoint col4Below3003 col5Below3003 := by decide
private theorem disjoint_col4_col6 : Disjoint col4Below3003 col6Below3003 := by decide
private theorem disjoint_col5_col6 : Disjoint col5Below3003 col6Below3003 := by decide

private theorem mem_col3Below3003 {a : ℕ} (ha : a < 3003) (h3 : 3 ∈ colSet a) :
    a ∈ col3Below3003 := by
  rcases h3 with ⟨n, _, h2k, hch⟩
  have hn27 : n ≤ 27 := by
    by_contra hgt
    push Not at hgt
    have hle : (28 : ℕ).choose 3 ≤ n.choose 3 := Nat.choose_le_choose 3 hgt
    rw [choose_28_3, hch] at hle
    omega
  simp only [col3Below3003, Finset.mem_image, Finset.mem_Icc]
  exact ⟨n, ⟨by omega, hn27⟩, by rw [fastChoose_eq_choose]; exact hch⟩

private theorem mem_col4Below3003 {a : ℕ} (ha : a < 3003) (h4 : 4 ∈ colSet a) :
    a ∈ col4Below3003 := by
  rcases h4 with ⟨n, _, h2k, hch⟩
  have hn17 : n ≤ 17 := by
    by_contra hgt
    push Not at hgt
    have hle : (18 : ℕ).choose 4 ≤ n.choose 4 := Nat.choose_le_choose 4 hgt
    rw [choose_18_4, hch] at hle
    omega
  simp only [col4Below3003, Finset.mem_image, Finset.mem_Icc]
  exact ⟨n, ⟨by omega, hn17⟩, by rw [fastChoose_eq_choose]; exact hch⟩

private theorem mem_col5Below3003 {a : ℕ} (ha : a < 3003) (h5 : 5 ∈ colSet a) :
    a ∈ col5Below3003 := by
  rcases h5 with ⟨n, _, h2k, hch⟩
  have hn14 : n ≤ 14 := by
    by_contra hgt
    push Not at hgt
    have hle : (15 : ℕ).choose 5 ≤ n.choose 5 := Nat.choose_le_choose 5 hgt
    rw [choose_15_5, hch] at hle
    omega
  simp only [col5Below3003, Finset.mem_image, Finset.mem_Icc]
  exact ⟨n, ⟨by omega, hn14⟩, by rw [fastChoose_eq_choose]; exact hch⟩

private theorem mem_col6Below3003 {a : ℕ} (ha : a < 3003) (h6 : 6 ∈ colSet a) :
    a ∈ col6Below3003 := by
  rcases h6 with ⟨n, _, h2k, hch⟩
  have hn13 : n ≤ 13 := by
    by_contra hgt
    push Not at hgt
    have hle : (14 : ℕ).choose 6 ≤ n.choose 6 := Nat.choose_le_choose 6 hgt
    rw [choose_14_6, hch] at hle
    omega
  simp only [col6Below3003, Finset.mem_image, Finset.mem_Icc]
  exact ⟨n, ⟨by omega, hn13⟩, by rw [fastChoose_eq_choose]; exact hch⟩

/-- `3003` is the smallest natural number with half-triangle multiplicity `≥ 4`:
every `a < 3003` has `(repSet a).ncard ≤ 3`. -/
theorem ncard_le_three_of_lt_3003 {a : ℕ} (ha : a < 3003) :
    (repSet a).ncard ≤ 3 := by
  rw [repSet_ncard_eq_colSet_ncard]
  by_cases hge4 : ∃ k ∈ colSet a, 4 ≤ k
  · rcases hge4 with ⟨k₀, hk₀_mem, hk₀_ge4⟩
    rcases hk₀_mem with ⟨n₀, hk₀_1, h2k₀, hch₀⟩
    have hk₀_lt7 : k₀ < 7 :=
      col_lt_of_lt_centralBinom h2k₀ hch₀ (by rw [choose_14_7]; omega)
    have hsub : colSet a ⊆ (({1, 2, k₀} : Finset ℕ) : Set ℕ) := by
      intro k hk
      rcases hk with ⟨n, hk1, h2k, hch⟩
      have hk_lt7 : k < 7 :=
        col_lt_of_lt_centralBinom h2k hch (by rw [choose_14_7]; omega)
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      have hk_mem : k ∈ colSet a := ⟨n, hk1, h2k, hch⟩
      have hk₀_col : k₀ ∈ colSet a := ⟨n₀, hk₀_1, h2k₀, hch₀⟩
      interval_cases k
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exfalso
        have h3 := mem_col3Below3003 ha hk_mem
        interval_cases k₀
        · exact Finset.disjoint_left.mp disjoint_col3_col4 h3 (mem_col4Below3003 ha hk₀_col)
        · exact Finset.disjoint_left.mp disjoint_col3_col5 h3 (mem_col5Below3003 ha hk₀_col)
        · exact Finset.disjoint_left.mp disjoint_col3_col6 h3 (mem_col6Below3003 ha hk₀_col)
      · right; right
        have h4 := mem_col4Below3003 ha hk_mem
        interval_cases k₀
        · rfl
        · exact absurd (mem_col5Below3003 ha hk₀_col) (Finset.disjoint_left.mp disjoint_col4_col5 h4)
        · exact absurd (mem_col6Below3003 ha hk₀_col) (Finset.disjoint_left.mp disjoint_col4_col6 h4)
      · right; right
        have h5 := mem_col5Below3003 ha hk_mem
        interval_cases k₀
        · exact absurd h5 (Finset.disjoint_left.mp disjoint_col4_col5 (mem_col4Below3003 ha hk₀_col))
        · rfl
        · exact absurd (mem_col6Below3003 ha hk₀_col) (Finset.disjoint_left.mp disjoint_col5_col6 h5)
      · right; right
        have h6 := mem_col6Below3003 ha hk_mem
        interval_cases k₀
        · exact absurd h6 (Finset.disjoint_left.mp disjoint_col4_col6 (mem_col4Below3003 ha hk₀_col))
        · exact absurd h6 (Finset.disjoint_left.mp disjoint_col5_col6 (mem_col5Below3003 ha hk₀_col))
        · rfl
    calc (colSet a).ncard
        ≤ (({1, 2, k₀} : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ({1, 2, k₀} : Finset ℕ).card := Set.ncard_coe_finset _
      _ ≤ 3 := by
          calc ({1, 2, k₀} : Finset ℕ).card
              ≤ ({2, k₀} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({k₀} : Finset ℕ).card + 1 + 1 := by
                have := Finset.card_insert_le 2 ({k₀} : Finset ℕ); omega
            _ = 3 := by simp
  · push Not at hge4
    have hsub : colSet a ⊆ ((Finset.Icc 1 3 : Finset ℕ) : Set ℕ) := by
      intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc]
      rcases hk with ⟨n, hk1, h2k, hch⟩
      exact ⟨hk1, by have := hge4 k ⟨n, hk1, h2k, hch⟩; omega⟩
    calc (colSet a).ncard
        ≤ ((Finset.Icc 1 3 : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.Icc 1 3).card := Set.ncard_coe_finset _
      _ = 3 := by decide

end Erdos849
