/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Erdos849.Main

/- Source: https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/ErdosProblems/849.lean
The set expression from erdos_849 is named rows here. Upstream opens Nat.
Only the definition is extracted. The partial results below are local. -/
namespace Erdos849.FC

open Nat

def rows (a : ℕ) : Set ℕ :=
  {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a}

theorem rows_eq (a : ℕ) : rows a = Erdos849.repSet a := rfl

theorem realize (t : ℕ) (ht : 1 ≤ t) (h4 : t ≤ 4) :
    ∃ a : ℕ, (rows a).ncard = t :=
  Erdos849.erdos_849_le_four t ht h4

theorem log_two (a : ℕ) : (rows a).ncard ≤ Nat.log 2 a :=
  Erdos849.repSet_ncard_le_log2 a

theorem log_three (a : ℕ) : (rows a).ncard ≤ 1 + Nat.log 3 (a / 2) :=
  Erdos849.repSet_ncard_le_one_add_log3 a

theorem four : (rows 3003).ncard = 4 := Erdos849.repSet_3003_ncard

theorem minimal {a : ℕ} (h : a < 3003) : (rows a).ncard ≤ 3 :=
  Erdos849.ncard_le_three_of_lt_3003 h

theorem infinitely_many_one : Set.Infinite {a : ℕ | (rows a).ncard = 1} :=
  Erdos849.infinite_mult_eq_one

theorem infinitely_many_two : Set.Infinite {a : ℕ | (rows a).ncard = 2} :=
  Erdos849.infinite_mult_eq_two

theorem infinitely_many_at_least_three : Set.Infinite {a : ℕ | 3 ≤ (rows a).ncard} :=
  Erdos849.infinite_mult_ge_three

end Erdos849.FC
