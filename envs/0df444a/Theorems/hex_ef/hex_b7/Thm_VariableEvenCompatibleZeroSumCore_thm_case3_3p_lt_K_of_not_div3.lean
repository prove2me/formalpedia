-- Prove2me | Theorems.hex_ef.hex_b7.Thm_VariableEvenCompatibleZeroSumCore_thm_case3_3p_lt_K_of_not_div3
-- name    : VariableEvenCompatibleZeroSumCore.thm_case3_3p_lt_K_of_not_div3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:33:26.198056+00:00
-- url     : https://prove2.me/theorems/efb75f02-44f3-5ed4-8609-67c1aaa590b4
-- title:
--   Thm case3 3p lt K of not div3 (ARR-2026-54S4DN3GFX947RB8)
-- statement:
--   Formalized theorem `VariableEvenCompatibleZeroSumCore.thm_case3_3p_lt_K_of_not_div3` from **Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups** (`ARR-2026-54S4DN3GFX947RB8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L213-L215

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case3_3p_lt_K_of_not_div3 (K p : Nat) (hle : 3 * p ≤ K) (hndiv : K % 3 ≠ 0) :
    3 * p ≤ K - 1 := by sorry
