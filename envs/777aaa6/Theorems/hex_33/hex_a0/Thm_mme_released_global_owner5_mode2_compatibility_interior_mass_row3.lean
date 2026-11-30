-- Prove2me | Theorems.hex_33.hex_a0.Thm_mme_released_global_owner5_mode2_compatibility_interior_mass_row3
-- name    : mme_released_global_owner5_mode2_compatibility_interior_mass_row3
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T03:28:25.562767+00:00
-- url     : https://prove2.me/theorems/33a0d915-1cb4-4ada-8a54-be34bd468c09
-- title:
--   owner5 mode2 compatibility interior mass row3
-- statement:
--   For owner 5, mode 2, and coordinate pool 3, the stated integer table divided by 10^60 equals the sum of the released joint atom masses of each word in the indicated cells. Compatibility interior rows exclude the exact boundary predicate displayed in the statement.
-- source:
--   Exact released rational CW profile and joint atom counts.

import Definitions.hex_c8.hex_a3.Def_mme_released_global_profile_data
open scoped BigOperators
open MME MME.ReleasedGlobal MME.MoreAsymmetryExactSeed

theorem mme_released_global_owner5_mode2_compatibility_interior_mass_row3 : ∀ w : Word,
    ((([0, 0, 0, 0, 0, 2209522426726650905522843477237944500000000000000000000000, 0, 2209522426726650905522843477237944500000000000000000000000, 0, 0, 0, 2608217833686541949388649619296423766211206877500000000000, 0, 78508238863038755840701217912023777967577586245000000000000, 0, 2608217833686541949388649619296423766211206877500000000000, 0, 0, 0, 2608217809713116582847677878435499160536523976000000000000, 0, 2608217809713116582847677878435499160536523976000000000000, 0, 0, 0, 0, 0, 0, 0, 2608217833686541949388649619296423766211206877500000000000, 0, 78508238863038755840701217912023777967577586245000000000000, 0, 2608217833686541949388649619296423766211206877500000000000, 0, 0, 0, 78508241953148062026734180888188262178926952048000000000000, 0, 78508241953148062026734180888188262178926952048000000000000, 0, 0, 0, 0, 0, 2209517930787214162569102727086169500000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2608217809713116582847677878435499160536523976000000000000, 0, 2608217809713116582847677878435499160536523976000000000000, 0, 0, 0, 0, 0, 2209517930787214162569102727086169500000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (27 * (w 0).val + 9 * (w 1).val + 3 * (w 2).val + (w 3).val) 0 : ℕ) : ℚ) / 1000000000000000000000000000000000000000000000000000000000000 =
    ∑ s : Fin 45, if ¬ (((shape s).val 0).val = 0 ∨ ((shape s).val 1).val = 0) ∧ (shape s).val 2 = 3 then ((alpha 5 s * ((jointRows 5 s).map (fun a => if atom a.1 2 = w then a.2 else 0)).sum : ℕ) : ℚ) / (denominator : ℚ) ^ 5 else 0 := by sorry
