-- Prove2me | Theorems.hex_14.hex_cb.Thm_mme_released_global_owner3_mode1_compatibility_interior_mass_row5
-- name    : mme_released_global_owner3_mode1_compatibility_interior_mass_row5
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T02:19:29.695459+00:00
-- url     : https://prove2.me/theorems/14cb8ce7-e338-49b7-be56-da4c1432c6c1
-- title:
--   owner3 mode1 compatibility interior mass row5
-- statement:
--   For owner 3, mode 1, and coordinate pool 5, the stated integer table divided by 10^60 equals the sum of the released joint atom masses of each word in the indicated cells. Compatibility interior rows exclude the exact boundary predicate displayed in the statement.
-- source:
--   Exact released rational CW profile and joint atom counts.

import Definitions.hex_c8.hex_a3.Def_mme_released_global_profile_data
open scoped BigOperators
open MME MME.ReleasedGlobal MME.MoreAsymmetryExactSeed

theorem mme_released_global_owner3_mode1_compatibility_interior_mass_row5 : ∀ w : Word,
    ((([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114109016992483770115691776462670500000000000000000000000, 0, 0, 0, 0, 0, 136396857550185067419515429205670014946630956000000000000, 0, 136396857554936735353515429205670014946630956000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114109016973477098379691776462670500000000000000000000000, 0, 0, 0, 0, 0, 5663402110929415136603891533954116970106738088000000000000, 0, 5663402108914707932587891533954116970106738088000000000000, 0, 0, 0, 136396912439370166539183592933284791513301600000000000000, 0, 5663404747766129153061042913185673916973396800000000000000, 0, 136396912448873502407183592933284791513301600000000000000, 0, 0, 0, 0, 0, 0, 0, 136396857550185067419515429205670014946630956000000000000, 0, 136396857550185067419515429205670014946630956000000000000, 0, 0, 0, 136396912448873502407183592933284791513301600000000000000, 0, 5663404746844305573865042913185673916973396800000000000000, 0, 136396912434618498605183592933284791513301600000000000000, 0, 0, 0, 114105939358146879115975732119629000000000000000000000000, 0, 114105939244106848699975732119629000000000000000000000000, 0, 0, 0, 0, 0] : List ℕ).getD (27 * (w 0).val + 9 * (w 1).val + 3 * (w 2).val + (w 3).val) 0 : ℕ) : ℚ) / 1000000000000000000000000000000000000000000000000000000000000 =
    ∑ s : Fin 45, if ¬ (((shape s).val 2).val = 0) ∧ (shape s).val 1 = 5 then ((alpha 3 s * ((jointRows 3 s).map (fun a => if atom a.1 1 = w then a.2 else 0)).sum : ℕ) : ℚ) / (denominator : ℚ) ^ 5 else 0 := by sorry
