-- Prove2me | Theorems.hex_f4.hex_c5.Thm_VariableEvenCompatibleZeroSumCore_thm_case3_dj_le_K_minus_3
-- name    : VariableEvenCompatibleZeroSumCore.thm_case3_dj_le_K_minus_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:33:31.844668+00:00
-- url     : https://prove2.me/theorems/f4c5dd04-a5b7-5161-98ae-1fd228a6db7f
-- title:
--   Thm case3 dj le K minus 3: Every block r_j <= 4K - 4 with r_j = 2 (mod 4) satisfies r_j <= 4K - 6 and (r_j - 6)/4 <= K - 3
-- statement:
--   Every block r_j <= 4K - 4 with r_j = 2 (mod 4) satisfies r_j <= 4K - 6 and (r_j - 6)/4 <= K - 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariableEvenCompatibleZeroSumCore.thm_case3_dj_le_K_minus_3` from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L217-L221

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case3_dj_le_K_minus_3 (K r : Nat)
    (hK : 4 ≤ K) (hr_lo : 6 ≤ r) (hr_hi : r ≤ 4 * K - 4) (hmod : r % 4 = 2) :
    r ≤ 4 * K - 6 ∧ (r - 6) / 4 ≤ K - 3 := by sorry
