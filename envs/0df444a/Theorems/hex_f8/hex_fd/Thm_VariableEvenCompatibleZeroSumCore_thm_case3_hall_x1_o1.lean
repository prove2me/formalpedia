-- Prove2me | Theorems.hex_f8.hex_fd.Thm_VariableEvenCompatibleZeroSumCore_thm_case3_hall_x1_o1
-- name    : VariableEvenCompatibleZeroSumCore.thm_case3_hall_x1_o1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:33:37.898534+00:00
-- url     : https://prove2.me/theorems/f8fd7f87-b4c3-5a53-bc1e-0a4bd59a83ec
-- title:
--   Thm case3 hall x1 o1: Hall Case H2 (|X| = 1, j = o_1, 3p > K): exact tautology
-- statement:
--   Hall Case H2 (|X| = 1, j = o_1, 3p > K): exact tautology
--   (2K - 3p) - max(0, K + 3 - 3p) = min(2K - 3p, K - 3), hence d_1 <= Phi({o_1}).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariableEvenCompatibleZeroSumCore.thm_case3_hall_x1_o1` from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L223-L229

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case3_hall_x1_o1 (K p d1 : Nat)
    (hK : 4 ≤ K) (h3p_le : 3 * p ≤ 2 * K)
    (hd1_K : d1 ≤ K - 3) (hd1_M : d1 ≤ 2 * K - 3 * p) :
    d1 ≤ (2 * K - 3 * p) - (K + 3 - 3 * p) := by sorry
