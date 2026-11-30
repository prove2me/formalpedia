-- Prove2me | Theorems.hex_90.hex_84.Thm_mme_released_global_owner1_mode1_compatibility_interior_mass_row5
-- name    : mme_released_global_owner1_mode1_compatibility_interior_mass_row5
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T01:09:23.279614+00:00
-- url     : https://prove2.me/theorems/9084a827-567e-43cd-9d3d-bddb42d97c0d
-- title:
--   owner1 mode1 compatibility interior mass row5
-- statement:
--   For owner 1, mode 1, and coordinate pool 5, the stated integer table divided by 10^60 equals the sum of the released joint atom masses of each word in the indicated cells. Compatibility interior rows exclude the exact boundary predicate displayed in the statement.
-- source:
--   Exact released rational CW profile and joint atom counts.

import Definitions.hex_c8.hex_a3.Def_mme_released_global_profile_data
open scoped BigOperators
open MME MME.ReleasedGlobal MME.MoreAsymmetryExactSeed

theorem mme_released_global_owner1_mode1_compatibility_interior_mass_row5 : ∀ w : Word,
    ((([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114127537923584938592831296801512000000000000000000000000, 0, 0, 0, 0, 0, 136513514845374592299798507070852653433008721000000000000, 0, 136513514845374592299798507070852653433008721000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114127537923584938592831296801512000000000000000000000000, 0, 0, 0, 0, 0, 5663067556833879446401481137074221693133982558000000000000, 0, 5663067551645038594297481137074221693133982558000000000000, 0, 0, 0, 136513494780740413744913334205767534783815861000000000000, 0, 5663066093047235938884176063476696930432368278000000000000, 0, 136513494780740413744913334205767534783815861000000000000, 0, 0, 0, 0, 0, 0, 0, 136513514835871220775798507070852653433008721000000000000, 0, 136513514845374592299798507070852653433008721000000000000, 0, 0, 0, 136513494780740413744913334205767534783815861000000000000, 0, 5663066093223048312078176063476696930432368278000000000000, 0, 136513494766485356458913334205767534783815861000000000000, 0, 0, 0, 114129122932953003320087820094329000000000000000000000000, 0, 114129122989973232464087820094329000000000000000000000000, 0, 0, 0, 0, 0] : List ℕ).getD (27 * (w 0).val + 9 * (w 1).val + 3 * (w 2).val + (w 3).val) 0 : ℕ) : ℚ) / 1000000000000000000000000000000000000000000000000000000000000 =
    ∑ s : Fin 45, if ¬ (((shape s).val 2).val = 0) ∧ (shape s).val 1 = 5 then ((alpha 1 s * ((jointRows 1 s).map (fun a => if atom a.1 1 = w then a.2 else 0)).sum : ℕ) : ℚ) / (denominator : ℚ) ^ 5 else 0 := by sorry
