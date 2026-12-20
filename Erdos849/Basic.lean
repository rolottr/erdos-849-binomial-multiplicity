import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

/-!
# Erdős Problem #849 — Structural Foundations and Cutoff Reduction

Defines the exact half-triangle multiplicity set `repSet a` matching
`FormalConjectures/ErdosProblems/849.lean`:
  `{n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ Nat.choose n k = a}`
and proves strict row/column monotonicity, uniqueness of `k` per row and `n` per column,
strict anti-monotonicity between `k` and `n`, exact cardinality equalities between
`repSet a`, `pairSet a`, and `colSet a`, and the general finite cutoff reduction.
-/

namespace Erdos849

/-- The set of row indices `n` in the half-triangle `1 ≤ k ≤ n / 2` where `C(n, k) = a`.
Matches `upstream_849.lean` verbatim. -/
def repSet (a : ℕ) : Set ℕ :=
  {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ Nat.choose n k = a}

/-- The set of half-triangle pairs `(n, k)` with `C(n, k) = a`. -/
def pairSet (a : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | 1 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ Nat.choose p.1 p.2 = a}

/-- The set of column indices `k ≥ 1` realizing `a` in the half-triangle `2 * k ≤ n`. -/
def colSet (a : ℕ) : Set ℕ :=
  {k : ℕ | ∃ n : ℕ, 1 ≤ k ∧ 2 * k ≤ n ∧ Nat.choose n k = a}

/-! ### Strict Row and Column Monotonicity -/

/-- One-step strict monotonicity along a row of Pascal's triangle up to the midpoint. -/
theorem choose_lt_choose_succ_of_two_mul_succ_le {n k : ℕ} (h : 2 * (k + 1) ≤ n) :
    n.choose k < n.choose (k + 1) := by
  have hpos : 0 < n.choose k := Nat.choose_pos (by omega)
  have heq : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := Nat.choose_succ_right_eq n k
  have hlt : k + 1 < n - k := by omega
  have hmul : n.choose k * (k + 1) < n.choose (k + 1) * (k + 1) := by
    rw [heq]
    exact Nat.mul_lt_mul_of_pos_left hlt hpos
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- Strict monotonicity of `k ↦ n.choose k` for `0 ≤ k ≤ n / 2`. -/
theorem choose_strictMono_half {n k₁ k₂ : ℕ} (h12 : k₁ < k₂) (h2 : 2 * k₂ ≤ n) :
    n.choose k₁ < n.choose k₂ := by
  induction k₂ with
  | zero => omega
  | succ m ih =>
    have hstep : n.choose m < n.choose (m + 1) :=
      choose_lt_choose_succ_of_two_mul_succ_le h2
    by_cases hkm : k₁ = m
    · subst hkm; exact hstep
    · exact lt_trans (ih (by omega) (by omega)) hstep

/-- Weak monotonicity of `k ↦ n.choose k` for `0 ≤ k₁ ≤ k₂ ≤ n / 2`. -/
theorem choose_le_choose_of_two_mul_le {n k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (h2 : 2 * k₂ ≤ n) :
    n.choose k₁ ≤ n.choose k₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (choose_strictMono_half hlt h2)

/-- One-step strict monotonicity down a column `k ≥ 1` of Pascal's triangle. -/
theorem choose_lt_succ_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    n.choose k < (n + 1).choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.choose_succ_succ]
  have hpos : 0 < n.choose m := Nat.choose_pos (by omega)
  omega

/-- Strict monotonicity of `n ↦ n.choose k` for `1 ≤ k ≤ n`. -/
theorem choose_strictMono_row {k n₁ n₂ : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n₁) (h12 : n₁ < n₂) :
    n₁.choose k < n₂.choose k := by
  induction n₂ with
  | zero => omega
  | succ m ih =>
    by_cases hnm : n₁ = m
    · subst hnm; exact choose_lt_succ_choose hk hkn
    · exact lt_trans (ih (by omega)) (choose_lt_succ_choose hk (by omega))

/-! ### Uniqueness, Anti-Monotonicity, and Bijections -/

/-- For a fixed row `n`, `k` in the half-triangle is uniquely determined by `n.choose k`. -/
theorem choose_eq_of_row_eq {n k₁ k₂ : ℕ} (h1 : 2 * k₁ ≤ n) (h2 : 2 * k₂ ≤ n)
    (heq : n.choose k₁ = n.choose k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (choose_strictMono_half hlt h2))
  · rfl
  · exact absurd heq (ne_of_gt (choose_strictMono_half hgt h1))

/-- For a fixed column `k ≥ 1`, `n ≥ k` is uniquely determined by `n.choose k`. -/
theorem choose_eq_of_col_eq {k n₁ n₂ : ℕ} (hk : 1 ≤ k) (h1 : k ≤ n₁) (h2 : k ≤ n₂)
    (heq : n₁.choose k = n₂.choose k) : n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (choose_strictMono_row hk h1 hlt))
  · rfl
  · exact absurd heq (ne_of_gt (choose_strictMono_row hk h2 hgt))

/-- Strict anti-monotonicity: among half-triangle representations of `a`, strictly larger `k`
forces strictly smaller `n`. -/
theorem pairSet_antitone_row {a : ℕ} {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁ ∈ pairSet a) (hp₂ : p₂ ∈ pairSet a) (hk : p₁.2 < p₂.2) :
    p₂.1 < p₁.1 := by
  rcases hp₁ with ⟨hk1, h21, heq1⟩
  rcases hp₂ with ⟨hk2, h22, heq2⟩
  by_contra hle
  push Not at hle
  have h1 : p₁.1.choose p₁.2 ≤ p₂.1.choose p₁.2 := Nat.choose_le_choose p₁.2 hle
  have h2 : p₂.1.choose p₁.2 < p₂.1.choose p₂.2 := choose_strictMono_half hk h22
  omega

/-- `repSet a` is the image of `pairSet a` under `Prod.fst`, which is injective on `pairSet a`. -/
theorem repSet_eq_fst_image_pairSet (a : ℕ) : repSet a = Prod.fst '' pairSet a := by
  ext n
  constructor
  · rintro ⟨k, hk, h2k, hch⟩
    exact ⟨(n, k), ⟨hk, h2k, hch⟩, rfl⟩
  · rintro ⟨⟨n', k⟩, ⟨hk, h2k, hch⟩, rfl⟩
    exact ⟨k, hk, h2k, hch⟩

theorem colSet_eq_snd_image_pairSet (a : ℕ) : colSet a = Prod.snd '' pairSet a := by
  ext k
  constructor
  · rintro ⟨n, hk, h2k, hch⟩
    exact ⟨(n, k), ⟨hk, h2k, hch⟩, rfl⟩
  · rintro ⟨⟨n, k'⟩, ⟨hk, h2k, hch⟩, rfl⟩
    exact ⟨n, hk, h2k, hch⟩

theorem fst_injOn_pairSet (a : ℕ) : Set.InjOn Prod.fst (pairSet a) := by
  rintro ⟨n₁, k₁⟩ ⟨_, h21, heq1⟩ ⟨n₂, k₂⟩ ⟨_, h22, heq2⟩ hfst
  dsimp at hfst
  subst hfst
  have hk : k₁ = k₂ := choose_eq_of_row_eq h21 h22 (heq1.trans heq2.symm)
  subst hk
  rfl

theorem snd_injOn_pairSet (a : ℕ) : Set.InjOn Prod.snd (pairSet a) := by
  rintro ⟨n₁, k₁⟩ ⟨hk1, h21, heq1⟩ ⟨n₂, k₂⟩ ⟨hk2, h22, heq2⟩ hsnd
  dsimp at hsnd
  subst hsnd
  have hn : n₁ = n₂ := choose_eq_of_col_eq hk1 (by omega) (by omega) (heq1.trans heq2.symm)
  subst hn
  rfl

/-! ### Degenerate Values, Cutoff Reduction, and Finiteness -/

theorem repSet_zero : repSet 0 = ∅ := by
  ext n
  simp only [repSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro k hk h2k hch
  have hpos : 0 < n.choose k := Nat.choose_pos (by omega)
  omega

theorem repSet_one : repSet 1 = ∅ := by
  ext n
  simp only [repSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro k hk h2k hch
  have hge : n ≤ n.choose k := by
    calc n = n.choose 1 := (Nat.choose_one_right n).symm
      _ ≤ n.choose k := choose_le_choose_of_two_mul_le hk h2k
  omega

theorem mem_repSet_self {a : ℕ} (ha : 2 ≤ a) : a ∈ repSet a :=
  ⟨1, le_rfl, ha, Nat.choose_one_right a⟩

/-- General Cutoff Reduction: for any `a` and `M` with `a < (M + 1).choose 2`,
every row `n ∈ repSet a` is either `n = a` (from `k = 1`) or satisfies `4 ≤ n ≤ M`. -/
theorem repSet_subset_cutoff {a M : ℕ} (hM : a < (M + 1).choose 2) :
    repSet a ⊆ insert a ((Finset.Icc 4 M : Finset ℕ) : Set ℕ) := by
  intro n hn
  rcases hn with ⟨k, hk, h2k, hch⟩
  by_cases hk1 : k = 1
  · subst hk1
    rw [Nat.choose_one_right] at hch
    exact Or.inl hch
  · right
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have hk2 : 2 ≤ k := by omega
    have hn4 : 4 ≤ n := by omega
    have hc2 : n.choose 2 ≤ a := by
      rw [← hch]
      exact choose_le_choose_of_two_mul_le hk2 h2k
    have hnM : n ≤ M := by
      by_contra hgt
      push Not at hgt
      have hle : (M + 1).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hgt
      omega
    exact ⟨hn4, hnM⟩

/-- Exact finite characterization of `repSet a` via the cutoff `M`. -/
theorem repSet_eq_finset {a M : ℕ} (ha : 2 ≤ a) (hM : a < (M + 1).choose 2) :
    repSet a =
      ((insert a ((Finset.Icc 4 M).filter
        (fun n => ((Finset.Icc 2 (n / 2)).filter (fun k => n.choose k = a)).Nonempty)) :
          Finset ℕ) : Set ℕ) := by
  ext n
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro hn
    rcases hn with ⟨k, hk, h2k, hch⟩
    by_cases hk1 : k = 1
    · subst hk1
      rw [Nat.choose_one_right] at hch
      exact Or.inl hch
    · right
      have hk2 : 2 ≤ k := by omega
      have hc2 : n.choose 2 ≤ a := by
        rw [← hch]
        exact choose_le_choose_of_two_mul_le hk2 h2k
      have hnM : n ≤ M := by
        by_contra hgt
        push Not at hgt
        have hle : (M + 1).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hgt
        omega
      refine ⟨⟨by omega, hnM⟩, ⟨k, ?_⟩⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hk2, by omega⟩, hch⟩
  · rintro (rfl | ⟨⟨_, _⟩, ⟨k, hkmem⟩⟩)
    · exact mem_repSet_self ha
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hkmem
      rcases hkmem with ⟨⟨hk2, hkhalf⟩, hch⟩
      exact ⟨k, by omega, by omega, hch⟩

/-- Every `repSet a` is finite. -/
theorem repSet_finite (a : ℕ) : (repSet a).Finite := by
  by_cases ha : a < 2
  · interval_cases a
    · rw [repSet_zero]; exact Set.finite_empty
    · rw [repSet_one]; exact Set.finite_empty
  · push Not at ha
    have hM : a < (a + 2).choose 2 := by
      rw [Nat.choose_two_right]
      have hsub : a + 2 - 1 = a + 1 := by omega
      rw [hsub]
      have hge : 2 * (a + 1) ≤ (a + 2) * (a + 1) := Nat.mul_le_mul_right (a + 1) (by omega)
      omega
    have hsub := repSet_subset_cutoff hM
    exact ((Finset.Icc 4 (a + 1)).finite_toSet.insert a).subset hsub

theorem pairSet_finite (a : ℕ) : (pairSet a).Finite := by
  have hfin : (Prod.fst '' pairSet a).Finite := by
    rw [← repSet_eq_fst_image_pairSet]; exact repSet_finite a
  exact hfin.of_finite_image (fst_injOn_pairSet a)

theorem colSet_finite (a : ℕ) : (colSet a).Finite := by
  rw [colSet_eq_snd_image_pairSet]
  exact (pairSet_finite a).image Prod.snd

private theorem ncard_image_of_injOn {α β : Type*} {s : Set α} {f : α → β}
    (hs : s.Finite) (hf : Set.InjOn f s) : (f '' s).ncard = s.ncard := by
  classical
  have himg : f '' s = ((hs.toFinset.image f : Finset β) : Set β) := by
    ext y; simp
  have hs_eq : s = ((hs.toFinset : Finset α) : Set α) := by
    ext x; simp
  rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  · conv_rhs => rw [hs_eq]
    rw [Set.ncard_coe_finset]
  · intro x hx y hy hxy
    exact hf (hs.mem_toFinset.mp hx) (hs.mem_toFinset.mp hy) hxy

/-- Counting distinct rows `n` equals counting distinct half-triangle pairs `(n, k)`. -/
theorem repSet_ncard_eq_pairSet_ncard (a : ℕ) : (repSet a).ncard = (pairSet a).ncard := by
  rw [repSet_eq_fst_image_pairSet]
  exact ncard_image_of_injOn (pairSet_finite a) (fst_injOn_pairSet a)

/-- Counting distinct rows `n` equals counting distinct columns `k ≥ 1`. -/
theorem repSet_ncard_eq_colSet_ncard (a : ℕ) : (repSet a).ncard = (colSet a).ncard := by
  rw [repSet_ncard_eq_pairSet_ncard, colSet_eq_snd_image_pairSet]
  exact (ncard_image_of_injOn (pairSet_finite a) (snd_injOn_pairSet a)).symm

end Erdos849
