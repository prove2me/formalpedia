-- Prove2me | Theorems.hex_ac.hex_03.Thm_mme_released_global_owner2_mode2_compatibility_interior_mass_row3
-- name    : mme_released_global_owner2_mode2_compatibility_interior_mass_row3
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T01:43:53.375395+00:00
-- url     : https://prove2.me/theorems/ac034f06-22a5-482a-9cc5-38c30115ad83
-- title:
--   owner2 mode2 compatibility interior mass row3
-- statement:
--   For owner 2, mode 2, and coordinate pool 3, the stated integer table divided by 10^60 equals the sum of the released joint atom masses of each word in the indicated cells. Compatibility interior rows exclude the exact boundary predicate displayed in the statement.
-- source:
--   Exact released rational CW profile and joint atom counts.

import Definitions.hex_c8.hex_a3.Def_mme_released_global_profile_data
open scoped BigOperators
open MME MME.ReleasedGlobal MME.MoreAsymmetryExactSeed

theorem mme_released_global_owner2_mode2_compatibility_interior_mass_row3 : ∀ w : Word,
    ((([0, 0, 0, 0, 0, 2209476809017849893853428099850720000000000000000000000000, 0, 2209476809017849893853428099850720000000000000000000000000, 0, 0, 0, 2607102333675538537906158037947871168938532401000000000000, 0, 78510622338195516445401101657377699162122935198000000000000, 0, 2607102333675538537906158037947871168938532401000000000000, 0, 0, 0, 2607102014451862050226576800469967118831814315000000000000, 0, 2607102014451862050226576800469967118831814315000000000000, 0, 0, 0, 0, 0, 0, 0, 2607102333675538537906158037947871168938532401000000000000, 0, 78510622338195516445401101657377699162122935198000000000000, 0, 2607102333675538537906158037947871168938532401000000000000, 0, 0, 0, 78510643907482904269438280917918014262336371370000000000000, 0, 78510643907482904269438280917918014262336371370000000000000, 0, 0, 0, 0, 0, 2209450975548928215041719648017890000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2607102014451862050226576800469967118831814315000000000000, 0, 2607102014451862050226576800469967118831814315000000000000, 0, 0, 0, 0, 0, 2209450975548928215041719648017890000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (27 * (w 0).val + 9 * (w 1).val + 3 * (w 2).val + (w 3).val) 0 : ℕ) : ℚ) / 1000000000000000000000000000000000000000000000000000000000000 =
    ∑ s : Fin 45, if ¬ (((shape s).val 0).val = 0 ∨ ((shape s).val 1).val = 0) ∧ (shape s).val 2 = 3 then ((alpha 2 s * ((jointRows 2 s).map (fun a => if atom a.1 2 = w then a.2 else 0)).sum : ℕ) : ℚ) / (denominator : ℚ) ^ 5 else 0 := by sorry
