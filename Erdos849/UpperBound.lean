import Erdos849.Basic
import Mathlib.Data.Nat.Log

/-!
# Erdős Problem #849 — Singmaster Logarithmic Upper Bounds

Proves monotonicity and exponential lower bounds for central binomial coefficients
`C(2k, k) ≥ 2^k` and `C(2k, k) ≥ 2 * 3^(k - 1)`, and deduces Singmaster's elementary
logarithmic upper bounds on half-triangle multiplicity:
  * `(repSet a).ncard ≤ Nat.log 2 a`
  * `(repSet a).ncard ≤ 1 + Nat.log 3 (a / 2)`
for all `a ≥ 2`.
-/

namespace Erdos849

private theorem add_one_mul_choose_eq (n k : ℕ) (hk : k ≤ n) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hk
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n + 1 by omega)
  have hsub : n + 1 - (k + 1) = n - k := by omega
  rw [hsub, Nat.factorial_succ k, Nat.factorial_succ n] at h2
  have hpos : 0 < k.factorial * (n - k).factorial :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))
  have hmul : ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) =
      ((n + 1).choose (k + 1) * (k + 1)) * (k.factorial * (n - k).factorial) := by
    calc ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial)
        = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by ring
      _ = (n + 1) * n.factorial := by rw [h1]
      _ = (n + 1).choose (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := h2.symm
      _ = ((n + 1).choose (k + 1) * (k + 1)) * (k.factorial * (n - k).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- Central binomial recurrence `(k + 1) * C(2k + 2, k + 1) = 2 * (2k + 1) * C(2k, k)`. -/
theorem centralBinom_step (k : ℕ) :
    (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have h1 : (2 * k + 2) * (2 * k + 1).choose k = (2 * k + 2).choose (k + 1) * (k + 1) :=
    add_one_mul_choose_eq (2 * k + 1) k (by omega)
  have h2 : (2 * k + 1) * (2 * k).choose k = (2 * k + 1).choose (k + 1) * (k + 1) :=
    add_one_mul_choose_eq (2 * k) k (by omega)
  have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
    have h := Nat.choose_symm (by omega : k ≤ 2 * k + 1)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at h
    exact h.symm
  have hmul : (2 * k + 2) * ((2 * k + 1).choose k * (k + 1)) =
      (2 * k + 2).choose (k + 1) * (k + 1) * (k + 1) := by
    calc (2 * k + 2) * ((2 * k + 1).choose k * (k + 1))
        = ((2 * k + 2) * (2 * k + 1).choose k) * (k + 1) := by ring
      _ = (2 * k + 2).choose (k + 1) * (k + 1) * (k + 1) := by rw [h1]
  rw [hsym, ← h2] at hmul
  have hmul' : (k + 1) * ((k + 1) * (2 * (k + 1)).choose (k + 1)) =
      (k + 1) * (2 * (2 * k + 1) * (2 * k).choose k) := by
    have h2k : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [h2k]
    linarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul'

/-- Central binomial coefficients are non-decreasing in `k`. -/
theorem centralBinom_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (2 * k₁).choose k₁ ≤ (2 * k₂).choose k₂ := by
  induction k₂ with
  | zero =>
    have hk : k₁ = 0 := by omega
    subst hk; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have hstep : (2 * m).choose m ≤ (2 * (m + 1)).choose (m + 1) := by
        have hs := centralBinom_step m
        have hle : (m + 1) * (2 * m).choose m ≤ (m + 1) * (2 * (m + 1)).choose (m + 1) := by
          rw [hs]
          have : m + 1 ≤ 2 * (2 * m + 1) := by omega
          exact Nat.mul_le_mul_right ((2 * m).choose m) this
        exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos m)
      exact le_trans (ih (by omega)) hstep

/-- Elementary lower bound `2^k ≤ C(2k, k)` for all `k : ℕ`. -/
theorem two_pow_le_centralBinom (k : ℕ) : 2 ^ k ≤ (2 * k).choose k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hs := centralBinom_step m
    have hle : (m + 1) * 2 ^ (m + 1) ≤ (m + 1) * (2 * (m + 1)).choose (m + 1) := by
      rw [hs]
      calc (m + 1) * 2 ^ (m + 1)
          = (2 * (m + 1)) * 2 ^ m := by ring
        _ ≤ (2 * (2 * m + 1)) * (2 * m).choose m :=
            Nat.mul_le_mul (by omega) ih
    exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos m)

/-- Sharper lower bound `2 * 3^(k - 1) ≤ C(2k, k)` for all `k ≥ 1`. -/
theorem two_mul_three_pow_le_centralBinom {k : ℕ} (hk : 1 ≤ k) :
    2 * 3 ^ (k - 1) ≤ (2 * k).choose k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have ihr : 2 * 3 ^ r ≤ (2 * (r + 1)).choose (r + 1) := ih (by omega)
      have hs := centralBinom_step (r + 1)
      have hle : (r + 2) * (2 * 3 ^ (r + 1)) ≤ (r + 2) * (2 * (r + 2)).choose (r + 2) := by
        rw [hs]
        calc (r + 2) * (2 * 3 ^ (r + 1))
            = (3 * (r + 2)) * (2 * 3 ^ r) := by ring
          _ ≤ (2 * (2 * (r + 1) + 1)) * (2 * (r + 1)).choose (r + 1) :=
              Nat.mul_le_mul (by omega) ihr
      exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos (r + 1))

/-- Singmaster's elementary logarithmic upper bound: `(repSet a).ncard ≤ Nat.log 2 a` for all `a`. -/
theorem repSet_ncard_le_log2 (a : ℕ) :
    (repSet a).ncard ≤ Nat.log 2 a := by
  rw [repSet_ncard_eq_colSet_ncard]
  have hsub : colSet a ⊆ ((Finset.Icc 1 (Nat.log 2 a) : Finset ℕ) : Set ℕ) := by
    intro k hk
    rcases hk with ⟨n, hk1, h2k, hch⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨hk1, ?_⟩
    have hpow : 2 ^ k ≤ a := by
      calc 2 ^ k ≤ (2 * k).choose k := two_pow_le_centralBinom k
        _ ≤ n.choose k := Nat.choose_le_choose k h2k
        _ = a := hch
    exact Nat.le_log_of_pow_le (by omega) hpow
  calc (colSet a).ncard
      ≤ ((Finset.Icc 1 (Nat.log 2 a) : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.Icc 1 (Nat.log 2 a)).card := Set.ncard_coe_finset _
    _ = Nat.log 2 a := by simp

/-- Sharpened Singmaster upper bound: `(repSet a).ncard ≤ 1 + Nat.log 3 (a / 2)` for all `a`. -/
theorem repSet_ncard_le_one_add_log3 (a : ℕ) :
    (repSet a).ncard ≤ 1 + Nat.log 3 (a / 2) := by
  rw [repSet_ncard_eq_colSet_ncard]
  have hsub : colSet a ⊆ ((Finset.Icc 1 (1 + Nat.log 3 (a / 2)) : Finset ℕ) : Set ℕ) := by
    intro k hk
    rcases hk with ⟨n, hk1, h2k, hch⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨hk1, ?_⟩
    have hpow2 : 2 * 3 ^ (k - 1) ≤ a := by
      calc 2 * 3 ^ (k - 1) ≤ (2 * k).choose k := two_mul_three_pow_le_centralBinom hk1
        _ ≤ n.choose k := Nat.choose_le_choose k h2k
        _ = a := hch
    have hpow : 3 ^ (k - 1) ≤ a / 2 := by omega
    have hlog : k - 1 ≤ Nat.log 3 (a / 2) := Nat.le_log_of_pow_le (by omega) hpow
    omega
  calc (colSet a).ncard
      ≤ ((Finset.Icc 1 (1 + Nat.log 3 (a / 2)) : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.Icc 1 (1 + Nat.log 3 (a / 2))).card := Set.ncard_coe_finset _
    _ = 1 + Nat.log 3 (a / 2) := by simp

end Erdos849
