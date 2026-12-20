#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

python3 scripts/lean_gate.py \
  --root . \
  --module Erdos849 \
  --theorem Erdos849.FC.rows_eq \
  --theorem Erdos849.FC.realize \
  --theorem Erdos849.FC.log_two \
  --theorem Erdos849.FC.log_three \
  --theorem Erdos849.FC.four \
  --theorem Erdos849.FC.minimal \
  --theorem Erdos849.FC.infinitely_many_one \
  --theorem Erdos849.FC.infinitely_many_two \
  --theorem Erdos849.FC.infinitely_many_at_least_three \
  --module Erdos849.Bridge \
  --theorem Erdos849.erdos_849_le_four \
  --theorem Erdos849.repSet_two \
  --theorem Erdos849.repSet_six \
  --theorem Erdos849.repSet_120 \
  --theorem Erdos849.repSet_3003 \
  --theorem Erdos849.repSet_3003_ncard \
  --theorem Erdos849.ncard_le_three_of_lt_3003 \
  --theorem Erdos849.repSet_subset_cutoff \
  --theorem Erdos849.repSet_eq_finset \
  --theorem Erdos849.repSet_finite \
  --theorem Erdos849.choose_strictMono_half \
  --theorem Erdos849.choose_strictMono_row \
  --theorem Erdos849.pairSet_antitone_row \
  --theorem Erdos849.repSet_ncard_eq_pairSet_ncard \
  --theorem Erdos849.repSet_ncard_eq_colSet_ncard \
  --theorem Erdos849.repSet_ncard_le_log2 \
  --theorem Erdos849.repSet_ncard_le_one_add_log3 \
  --theorem Erdos849.repSet_prime \
  --theorem Erdos849.infinite_mult_eq_one \
  --theorem Erdos849.repSet_prime_choose_two \
  --theorem Erdos849.repSet_prime_succ_choose_two \
  --theorem Erdos849.infinite_mult_eq_two \
  --theorem Erdos849.lind_choose_eq \
  --theorem Erdos849.lind_mult_ge_three \
  --theorem Erdos849.infinite_mult_ge_three \
  --theorem Erdos849.repSet_defeq_upstream \
  --theorem Erdos849.witness_zero_ncard \
  --theorem Erdos849.witness_one_ncard \
  --theorem Erdos849.witness_cutoff_3003 \
  --theorem Erdos849.witness_prime_five \
  --theorem Erdos849.witness_prime_five_choose_two \
  --theorem Erdos849.witness_prime_five_succ_choose_two \
  --theorem Erdos849.witness_lind_one \
  --theorem Erdos849.witness_lind_two \
  --theorem Erdos849.witness_le_four_nonvacuous \
  --theorem Erdos849.witness_log_bounds_3003

python3 checks/849_check.py --self-test
python3 checks/849_check.py
python3 search/search_849_lind.py --self-test
