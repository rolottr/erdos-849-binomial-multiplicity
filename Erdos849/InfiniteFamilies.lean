import Erdos849.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Erdős Problem #849 — Infinite Families for Multiplicities `= 1`, `= 2`, and `≥ 3`

Proves:
  1. **Exact Multiplicity 1 (All Primes):**
     For every prime `p`, `repSet p = {p}` and `(repSet p).ncard = 1`, yielding
     `infinite_mult_eq_one`.
  2. **Exact Multiplicity 2 (Prime Triangular Numbers):**
     For every prime `p ≥ 5`, `repSet (p.choose 2) = {p, p.choose 2}` and
     `repSet ((p + 1).choose 2) = {p + 1, (p + 1).choose 2}` (both of `ncard = 2`),
     yielding `infinite_mult_eq_two`.
  3. **Lind's Infinite Family (Multiplicity `≥ 3`):**
     Using Cassini's identity on `Nat.fib`, for every `i ≥ 1` with
     `n_i = F_{2i+2} * F_{2i+3}` and `k_i = F_{2i} * F_{2i+3}`,
     `C(n_i, k_i) = C(n_i - 1, k_i + 1)` with three distinct half-triangle rows
     `n_i - 1 < n_i < C(n_i, k_i)`, yielding `infinite_mult_ge_three`.
-/

namespace Erdos849

/-! ### Prime Divisibility Obstruction and Exact Multiplicity `= 1` -/

/-- A prime `p` cannot divide `n.choose k` when `n < p` and `k ≤ n`. -/
theorem not_prime_dvd_choose_of_lt {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) (hnp : n < p) :
    ¬ (p ∣ n.choose k) := by
  intro hdvd
  have hfac : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hkn
  have hdvd_fac : p ∣ n.factorial := by
    rw [← hfac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  have hle : p ≤ n := (hp.dvd_factorial).mp hdvd_fac
  omega

/-- Every prime `p` appears in the half-triangle ONLY at `(p, 1)`. -/
theorem repSet_prime {p : ℕ} (hp : p.Prime) : repSet p = {p} := by
  ext n
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, h2k, hch⟩
    by_cases hk1 : k = 1
    · subst hk1
      rw [Nat.choose_one_right] at hch
      exact hch
    · exfalso
      by_cases hnp : n < p
      · exact not_prime_dvd_choose_of_lt hp (k := k) (by omega) hnp (by rw [hch])
      · push Not at hnp
        have hlt : n < n.choose k := by
          calc n = n.choose 1 := (Nat.choose_one_right n).symm
            _ < n.choose k := choose_strictMono_half (by omega) h2k
        omega
  · rintro rfl
    exact mem_repSet_self hp.two_le

theorem repSet_prime_ncard {p : ℕ} (hp : p.Prime) : (repSet p).ncard = 1 := by
  rw [repSet_prime hp, Set.ncard_singleton]

/-- Infinitely many `a : ℕ` have exact half-triangle multiplicity `1`. -/
theorem infinite_mult_eq_one :
    Set.Infinite {a : ℕ | {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ Nat.choose n k = a}.ncard = 1} := by
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (N + 1)
  exact ⟨p, repSet_prime_ncard hp, by omega⟩

/-! ### Prime Triangular Families with Exact Multiplicity `= 2` -/

private theorem prime_dvd_choose_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ∣ p.choose 2 := by
  have heq : p.choose 2 * 2 = p * (p - 1) := by
    have h := Nat.choose_succ_right_eq p 1
    rw [Nat.choose_one_right] at h
    exact h
  have hdvd : p ∣ p.choose 2 * 2 := by
    rw [heq]
    exact dvd_mul_right p (p - 1)
  rcases hp.dvd_mul.mp hdvd with h | h2
  · exact h
  · have hle : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega

private theorem prime_dvd_succ_choose_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ∣ (p + 1).choose 2 := by
  have heq : (p + 1).choose 2 * 2 = (p + 1) * p := by
    have h := Nat.choose_succ_right_eq (p + 1) 1
    rw [Nat.choose_one_right] at h
    simpa using h
  have hdvd : p ∣ (p + 1).choose 2 * 2 := by
    rw [heq]
    exact dvd_mul_left p (p + 1)
  rcases hp.dvd_mul.mp hdvd with h | h2
  · exact h
  · have hle : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega

/-- For every prime `p ≥ 5`, `C(p, 2)` appears in the half-triangle ONLY at rows `p` and `C(p, 2)`. -/
theorem repSet_prime_choose_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    repSet (p.choose 2) = {p, p.choose 2} := by
  have hlt_p : p < p.choose 2 := by
    calc p = p.choose 1 := (Nat.choose_one_right p).symm
      _ < p.choose 2 := choose_strictMono_half (by omega) (by omega)
  ext n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, h2k, hch⟩
    by_cases hk1 : k = 1
    · subst hk1
      right; rw [Nat.choose_one_right] at hch; exact hch
    · by_cases hk2 : k = 2
      · subst hk2
        left; exact choose_eq_of_col_eq (by omega) (by omega) (by omega) hch
      · exfalso
        have hk3 : 2 < k := by omega
        have hp_pair : (p, 2) ∈ pairSet (p.choose 2) := ⟨by omega, by omega, rfl⟩
        have hn_pair : (n, k) ∈ pairSet (p.choose 2) := ⟨hk, h2k, hch⟩
        have hnp : n < p := pairSet_antitone_row hp_pair hn_pair hk3
        have hdvd : p ∣ n.choose k := by rw [hch]; exact prime_dvd_choose_two hp hp5
        exact not_prime_dvd_choose_of_lt hp (by omega) hnp hdvd
  · rintro (rfl | rfl)
    · exact ⟨2, by omega, by omega, rfl⟩
    · exact mem_repSet_self (by omega)

theorem repSet_prime_choose_two_ncard {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (repSet (p.choose 2)).ncard = 2 := by
  have hne : p ≠ p.choose 2 := by
    have hlt : p < p.choose 2 := by
      calc p = p.choose 1 := (Nat.choose_one_right p).symm
        _ < p.choose 2 := choose_strictMono_half (by omega) (by omega)
    omega
  rw [repSet_prime_choose_two hp hp5]
  have h : ({p, p.choose 2} : Set ℕ) = (({p, p.choose 2} : Finset ℕ) : Set ℕ) := by simp
  rw [h, Set.ncard_coe_finset, Finset.card_pair hne]

/-- For every prime `p ≥ 5`, `C(p + 1, 2)` also has exact half-triangle multiplicity `2`. -/
theorem repSet_prime_succ_choose_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    repSet ((p + 1).choose 2) = {p + 1, (p + 1).choose 2} := by
  have hlt_p : p + 1 < (p + 1).choose 2 := by
    calc p + 1 = (p + 1).choose 1 := (Nat.choose_one_right (p + 1)).symm
      _ < (p + 1).choose 2 := choose_strictMono_half (by omega) (by omega)
  ext n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, h2k, hch⟩
    by_cases hk1 : k = 1
    · subst hk1
      right; rw [Nat.choose_one_right] at hch; exact hch
    · by_cases hk2 : k = 2
      · subst hk2
        left; exact choose_eq_of_col_eq (by omega) (by omega) (by omega) hch
      · exfalso
        have hk3 : 2 < k := by omega
        have hp_pair : (p + 1, 2) ∈ pairSet ((p + 1).choose 2) := ⟨by omega, by omega, rfl⟩
        have hn_pair : (n, k) ∈ pairSet ((p + 1).choose 2) := ⟨hk, h2k, hch⟩
        have hn_lt : n < p + 1 := pairSet_antitone_row hp_pair hn_pair hk3
        by_cases hnp : n < p
        · have hdvd : p ∣ n.choose k := by rw [hch]; exact prime_dvd_succ_choose_two hp hp5
          exact not_prime_dvd_choose_of_lt hp (by omega) hnp hdvd
        · have hneq : n = p := by omega
          subst n
          have hp6 : 6 ≤ p := by omega
          have hp7 : 7 ≤ p := by
            by_contra hlt7
            have hp_eq6 : p = 6 := by omega
            subst hp_eq6
            exact absurd hp (by decide)
          have hge3 : p.choose 3 ≤ p.choose k := choose_le_choose_of_two_mul_le (by omega) h2k
          have hc3 : p.choose 3 * 6 = p * (p - 1) * (p - 2) := by
            have e1 := Nat.choose_succ_right_eq p 1
            have e2 := Nat.choose_succ_right_eq p 2
            rw [Nat.choose_one_right] at e1
            calc p.choose 3 * 6
                = (p.choose 3 * 3) * 2 := by ring
              _ = (p.choose 2 * (p - 2)) * 2 := by rw [e2]
              _ = (p.choose 2 * 2) * (p - 2) := by ring
              _ = p * (p - 1) * (p - 2) := by rw [e1]
          have hc2 : (p + 1).choose 2 * 6 = 3 * (p + 1) * p := by
            have e1 := Nat.choose_succ_right_eq (p + 1) 1
            rw [Nat.choose_one_right] at e1
            have e1' : (p + 1).choose 2 * 2 = (p + 1) * p := by simpa using e1
            calc (p + 1).choose 2 * 6
                = ((p + 1).choose 2 * 2) * 3 := by ring
              _ = (p + 1) * p * 3 := by rw [e1']
              _ = 3 * (p + 1) * p := by ring
          have hgt : (p + 1).choose 2 * 6 < p.choose 3 * 6 := by
            rw [hc2, hc3]
            have h1 : 3 * (p + 1) < (p - 1) * (p - 2) := by
              set q := p - 2
              have hq5 : 5 ≤ q := by omega
              have hp1 : p - 1 = q + 1 := by omega
              have hp0 : p = q + 2 := by omega
              rw [hp1, hp0]
              nlinarith
            have h2 : p * (3 * (p + 1)) < p * ((p - 1) * (p - 2)) :=
              Nat.mul_lt_mul_of_pos_left h1 (by omega)
            linarith
          omega
  · rintro (rfl | rfl)
    · exact ⟨2, by omega, by omega, rfl⟩
    · exact mem_repSet_self (by omega)

theorem repSet_prime_succ_choose_two_ncard {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (repSet ((p + 1).choose 2)).ncard = 2 := by
  have hne : p + 1 ≠ (p + 1).choose 2 := by
    have hlt : p + 1 < (p + 1).choose 2 := by
      calc p + 1 = (p + 1).choose 1 := (Nat.choose_one_right (p + 1)).symm
        _ < (p + 1).choose 2 := choose_strictMono_half (by omega) (by omega)
    omega
  rw [repSet_prime_succ_choose_two hp hp5]
  have h : ({p + 1, (p + 1).choose 2} : Set ℕ) = (({p + 1, (p + 1).choose 2} : Finset ℕ) : Set ℕ) := by simp
  rw [h, Set.ncard_coe_finset, Finset.card_pair hne]

/-- Infinitely many `a : ℕ` have exact half-triangle multiplicity `2`. -/
theorem infinite_mult_eq_two :
    Set.Infinite {a : ℕ | {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ Nat.choose n k = a}.ncard = 2} := by
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max 5 (N + 1))
  have hp5 : 5 ≤ p := le_trans (le_max_left _ _) hpge
  have hpN : N < p := by have := le_trans (le_max_right 5 (N + 1)) hpge; omega
  have hlt : p < p.choose 2 := by
    calc p = p.choose 1 := (Nat.choose_one_right p).symm
      _ < p.choose 2 := choose_strictMono_half (by omega) (by omega)
  exact ⟨p.choose 2, repSet_prime_choose_two_ncard hp hp5, by omega⟩

/-! ### Lind's Infinite Family (Multiplicity `≥ 3`) -/

/-- Coupled Cassini identity on even and odd Fibonacci indices (entirely in `ℕ`). -/
theorem fib_cassini_coupled (i : ℕ) :
    Nat.fib (2 * i + 1) * Nat.fib (2 * i + 3) = Nat.fib (2 * i + 2) ^ 2 + 1 ∧
    Nat.fib (2 * i) * Nat.fib (2 * i + 2) + 1 = Nat.fib (2 * i + 1) ^ 2 := by
  induction i with
  | zero =>
    constructor <;> decide
  | succ m ih =>
    rcases ih with ⟨h1, h2⟩
    have hc : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
      simpa [show 2 * m + 3 = (2 * m + 1) + 2 by omega] using Nat.fib_add_two (n := 2 * m + 1)
    have hd : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
      simpa [show 2 * m + 4 = (2 * m + 2) + 2 by omega] using Nat.fib_add_two (n := 2 * m + 2)
    have he : Nat.fib (2 * m + 5) = Nat.fib (2 * m + 3) + Nat.fib (2 * m + 4) := by
      simpa [show 2 * m + 5 = (2 * m + 3) + 2 by omega] using Nat.fib_add_two (n := 2 * m + 3)
    have hstep2 : Nat.fib (2 * (m + 1)) * Nat.fib (2 * (m + 1) + 2) + 1 =
        Nat.fib (2 * (m + 1) + 1) ^ 2 := by
      have hm1 : 2 * (m + 1) = 2 * m + 2 := by omega
      have hm2 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
      have hm3 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      rw [hm2, hm3, hm1, hd]
      nlinarith
    have hstep1 : Nat.fib (2 * (m + 1) + 1) * Nat.fib (2 * (m + 1) + 3) =
        Nat.fib (2 * (m + 1) + 2) ^ 2 + 1 := by
      have hm1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      have hm2 : 2 * (m + 1) + 3 = 2 * m + 5 := by omega
      have hm3 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
      rw [hm2, hm3, hm1, he]
      have hstep2' : Nat.fib (2 * m + 2) * Nat.fib (2 * m + 4) + 1 = Nat.fib (2 * m + 3) ^ 2 := by
        simpa [show 2 * (m + 1) = 2 * m + 2 by omega,
               show 2 * (m + 1) + 2 = 2 * m + 4 by omega,
               show 2 * (m + 1) + 1 = 2 * m + 3 by omega] using hstep2
      nlinarith
    exact ⟨hstep1, hstep2⟩

/-- Lind left identity: `F_{2i} * F_{2i+3} + 1 = F_{2i+1} * F_{2i+2}`. -/
theorem fib_lind_left (i : ℕ) :
    Nat.fib (2 * i) * Nat.fib (2 * i + 3) + 1 = Nat.fib (2 * i + 1) * Nat.fib (2 * i + 2) := by
  have h2 := (fib_cassini_coupled i).2
  have hf2 : Nat.fib (2 * i + 2) = Nat.fib (2 * i) + Nat.fib (2 * i + 1) :=
    Nat.fib_add_two
  have hf3 : Nat.fib (2 * i + 3) = Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2) := by
    simpa [show 2 * i + 3 = (2 * i + 1) + 2 by omega] using Nat.fib_add_two (n := 2 * i + 1)
  nlinarith

/-- Lind right identity: `F_{2i+1} * F_{2i+3} = F_{2i+2}^2 + 1`. -/
theorem fib_lind_right (i : ℕ) :
    Nat.fib (2 * i + 1) * Nat.fib (2 * i + 3) = Nat.fib (2 * i + 2) ^ 2 + 1 :=
  (fib_cassini_coupled i).1

/-- General algebraic criterion for adjacent-row binomial collision `C(n, k) = C(n - 1, k + 1)`. -/
theorem choose_eq_choose_pred_succ {n k : ℕ} (hkn : k + 2 ≤ n)
    (heq : n * (k + 1) = (n - k) * (n - k - 1)) :
    n.choose k = (n - 1).choose (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change (m + 1).choose k = m.choose (k + 1)
  have hkm : k + 1 ≤ m := by omega
  have hfac1 : (m + 1).choose k * k.factorial * (m + 1 - k).factorial = (m + 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hfac2 : m.choose (k + 1) * (k + 1).factorial * (m - (k + 1)).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial hkm
  have hsub1 : m + 1 - k = (m - k) + 1 := by omega
  have hsub2 : m - k = (m - (k + 1)) + 1 := by omega
  have hmk_fac : (m + 1 - k).factorial = (m + 1 - k) * (m - k) * (m - (k + 1)).factorial := by
    rw [hsub1, Nat.factorial_succ, hsub2, Nat.factorial_succ]
    ring
  have hk_fac : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hm_fac : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  set F : ℕ := (k + 1) * (m + 1 - k) * (m - k) * k.factorial * (m - (k + 1)).factorial
  have hF_pos : 0 < F := by
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) ?_) ?_
    · omega
    · omega
    · omega
    · exact Nat.factorial_pos k
    · exact Nat.factorial_pos (m - (k + 1))
  have hL : (m + 1).choose k * F = m.factorial * ((m + 1) * (k + 1)) := by
    calc (m + 1).choose k * F
        = ((m + 1).choose k * k.factorial * ((m + 1 - k) * (m - k) * (m - (k + 1)).factorial)) * (k + 1) := by
            dsimp [F]; ring
      _ = ((m + 1).choose k * k.factorial * (m + 1 - k).factorial) * (k + 1) := by rw [← hmk_fac]
      _ = (m + 1).factorial * (k + 1) := by rw [hfac1]
      _ = m.factorial * ((m + 1) * (k + 1)) := by rw [hm_fac]; ring
  have hR : m.choose (k + 1) * F = m.factorial * ((m + 1 - k) * (m - k)) := by
    calc m.choose (k + 1) * F
        = (m.choose (k + 1) * ((k + 1) * k.factorial) * (m - (k + 1)).factorial) * ((m + 1 - k) * (m - k)) := by
            dsimp [F]; ring
      _ = (m.choose (k + 1) * (k + 1).factorial * (m - (k + 1)).factorial) * ((m + 1 - k) * (m - k)) := by
            rw [← hk_fac]
      _ = m.factorial * ((m + 1 - k) * (m - k)) := by rw [hfac2]
  have hsub_eq : m + 1 - k - 1 = m - k := by omega
  rw [hsub_eq] at heq
  have hmul : (m + 1).choose k * F = m.choose (k + 1) * F := by
    rw [hL, hR, heq]
  exact Nat.eq_of_mul_eq_mul_right hF_pos hmul

/-- Lind's infinite family row parameter `n_i = F_{2i+2} * F_{2i+3}`. -/
def lindN (i : ℕ) : ℕ := Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3)

/-- Lind's infinite family column parameter `k_i = F_{2i} * F_{2i+3}`. -/
def lindK (i : ℕ) : ℕ := Nat.fib (2 * i) * Nat.fib (2 * i + 3)

/-- Lind's infinite family binomial value `a_i = C(n_i, k_i)`. -/
def lindVal (i : ℕ) : ℕ := (lindN i).choose (lindK i)

private theorem fib_ge_five_of_ge_five {n : ℕ} (hn : 5 ≤ n) : 5 ≤ Nat.fib n := by
  have h5 : Nat.fib 5 = 5 := by decide
  rw [← h5]
  exact Nat.fib_mono hn

private theorem lt_fib_two_mul_add_two (i : ℕ) : i < Nat.fib (2 * i + 2) := by
  induction i with
  | zero => decide
  | succ m ih =>
    have h1 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
      simpa [show 2 * m + 4 = (2 * m + 2) + 2 by omega] using Nat.fib_add_two (n := 2 * m + 2)
    have hpos : 1 ≤ Nat.fib (2 * m + 3) := Nat.fib_pos.mpr (by omega)
    have h2 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    rw [h2, h1]
    omega

/-- Key Lind identity: for all `i ≥ 1`, `C(lindN i, lindK i) = C(lindN i - 1, lindK i + 1)`. -/
theorem lind_choose_eq (i : ℕ) (hi : 1 ≤ i) :
    (lindN i).choose (lindK i) = (lindN i - 1).choose (lindK i + 1) := by
  have hsub_fib : Nat.fib (2 * i + 2) = Nat.fib (2 * i) + Nat.fib (2 * i + 1) :=
    Nat.fib_add_two
  have hf_diff : lindN i - lindK i = Nat.fib (2 * i + 1) * Nat.fib (2 * i + 3) := by
    unfold lindN lindK
    rw [hsub_fib, add_mul, add_tsub_cancel_left]
  have hf23_ge5 : 5 ≤ Nat.fib (2 * i + 3) := fib_ge_five_of_ge_five (by omega)
  have hf21_pos : 1 ≤ Nat.fib (2 * i + 1) := Nat.fib_pos.mpr (by omega)
  have hkn : lindK i + 2 ≤ lindN i := by
    have hge : 5 ≤ Nat.fib (2 * i + 1) * Nat.fib (2 * i + 3) := by nlinarith
    have hle : lindK i ≤ lindN i := by
      unfold lindN lindK; rw [hsub_fib]; nlinarith
    omega
  refine choose_eq_choose_pred_succ hkn ?_
  have hL : lindK i + 1 = Nat.fib (2 * i + 1) * Nat.fib (2 * i + 2) := fib_lind_left i
  have hR : lindN i - lindK i - 1 = Nat.fib (2 * i + 2) ^ 2 := by
    rw [hf_diff, fib_lind_right i, Nat.add_sub_cancel]
  rw [hL, hR, hf_diff]
  unfold lindN
  ring

/-- Every member of Lind's family (`i ≥ 1`) has half-triangle multiplicity at least `3`. -/
theorem lind_mult_ge_three (i : ℕ) (hi : 1 ≤ i) :
    3 ≤ (repSet (lindVal i)).ncard := by
  have hsub_fib : Nat.fib (2 * i + 2) = Nat.fib (2 * i) + Nat.fib (2 * i + 1) :=
    Nat.fib_add_two
  have hsub_fib1 : Nat.fib (2 * i + 1) = Nat.fib (2 * i - 1) + Nat.fib (2 * i) := by
    have h := Nat.fib_add_two (n := 2 * i - 1)
    have heq1 : 2 * i - 1 + 2 = 2 * i + 1 := by omega
    have heq2 : 2 * i - 1 + 1 = 2 * i := by omega
    rw [heq1, heq2] at h
    exact h
  have hf2i_pos : 1 ≤ Nat.fib (2 * i) := Nat.fib_pos.mpr (by omega)
  have hf2im1_pos : 1 ≤ Nat.fib (2 * i - 1) := Nat.fib_pos.mpr (by omega)
  have hf23_ge5 : 5 ≤ Nat.fib (2 * i + 3) := fib_ge_five_of_ge_five (by omega)
  have hk_ge5 : 5 ≤ lindK i := by unfold lindK; nlinarith
  have hgap : 2 * lindK i + 5 ≤ lindN i := by
    unfold lindN lindK
    have hdiff : Nat.fib (2 * i + 2) = 2 * Nat.fib (2 * i) + Nat.fib (2 * i - 1) := by omega
    rw [hdiff]
    nlinarith
  have hn_lt_a : lindN i < lindVal i := by
    unfold lindVal
    calc lindN i = (lindN i).choose 1 := (Nat.choose_one_right (lindN i)).symm
      _ < (lindN i).choose (lindK i) := choose_strictMono_half (by omega) (by omega)
  have hm1 : lindN i - 1 ∈ repSet (lindVal i) :=
    ⟨lindK i + 1, by omega, by omega, (lind_choose_eq i hi).symm⟩
  have hm2 : lindN i ∈ repSet (lindVal i) :=
    ⟨lindK i, by omega, by omega, rfl⟩
  have hm3 : lindVal i ∈ repSet (lindVal i) :=
    mem_repSet_self (by omega)
  let S : Finset ℕ := {lindN i - 1, lindN i, lindVal i}
  have hsub : (S : Set ℕ) ⊆ repSet (lindVal i) := by
    intro x hx
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hm1
    · exact hm2
    · exact hm3
  have hcard : S.card = 3 := by
    have h12 : lindN i - 1 ≠ lindN i := by omega
    have h13 : lindN i - 1 ≠ lindVal i := by omega
    have h23 : lindN i ≠ lindVal i := by omega
    simp [S, h12, h13, h23]
  calc 3 = S.card := hcard.symm
    _ = (S : Set ℕ).ncard := (Set.ncard_coe_finset S).symm
    _ ≤ (repSet (lindVal i)).ncard := Set.ncard_le_ncard hsub (repSet_finite (lindVal i))

/-- Lind's Infinite Family Theorem: infinitely many `a : ℕ` have half-triangle multiplicity `≥ 3`. -/
theorem infinite_mult_ge_three :
    Set.Infinite {a : ℕ | 3 ≤ {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ Nat.choose n k = a}.ncard} := by
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  let i := N + 1
  have hi : 1 ≤ i := by omega
  have hni_gt : N < lindN i := by
    have h1 : i < Nat.fib (2 * i + 2) := lt_fib_two_mul_add_two i
    have h2 : 1 ≤ Nat.fib (2 * i + 3) := Nat.fib_pos.mpr (by omega)
    have hi_eq : i = N + 1 := rfl
    unfold lindN
    nlinarith
  have ha_gt : lindN i < lindVal i := by
    have hsub_fib : Nat.fib (2 * i + 2) = Nat.fib (2 * i) + Nat.fib (2 * i + 1) :=
      Nat.fib_add_two
    have hsub_fib1 : Nat.fib (2 * i + 1) = Nat.fib (2 * i - 1) + Nat.fib (2 * i) := by
      have h := Nat.fib_add_two (n := 2 * i - 1)
      have heq1 : 2 * i - 1 + 2 = 2 * i + 1 := by omega
      have heq2 : 2 * i - 1 + 1 = 2 * i := by omega
      rw [heq1, heq2] at h
      exact h
    have hf2i_pos : 1 ≤ Nat.fib (2 * i) := Nat.fib_pos.mpr (by omega)
    have hf2im1_pos : 1 ≤ Nat.fib (2 * i - 1) := Nat.fib_pos.mpr (by omega)
    have hf23_ge5 : 5 ≤ Nat.fib (2 * i + 3) := fib_ge_five_of_ge_five (by omega)
    have hk_ge5 : 5 ≤ lindK i := by unfold lindK; nlinarith
    have hgap : 2 * lindK i ≤ lindN i := by
      unfold lindN lindK; nlinarith
    unfold lindVal
    calc lindN i = (lindN i).choose 1 := (Nat.choose_one_right (lindN i)).symm
      _ < (lindN i).choose (lindK i) := choose_strictMono_half (by omega) hgap
  exact ⟨lindVal i, lind_mult_ge_three i hi, by omega⟩

end Erdos849
