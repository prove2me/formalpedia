-- Prove2me | Theorems.hex_04.hex_15.Thm_mme_released_global_owner3_mode2_compatibility_interior_mass_row3
-- name    : mme_released_global_owner3_mode2_compatibility_interior_mass_row3
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T02:22:07.454462+00:00
-- url     : https://prove2.me/theorems/0415b302-1905-4419-963c-6a7cbba8e47f
-- title:
--   owner3 mode2 compatibility interior mass row3
-- statement:
--   For owner 3, mode 2, and coordinate pool 3, the stated integer table divided by 10^60 equals the sum of the released joint atom masses of each word in the indicated cells. Compatibility interior rows exclude the exact boundary predicate displayed in the statement.
-- source:
--   Exact released rational CW profile and joint atom counts.

import Definitions.hex_c8.hex_a3.Def_mme_released_global_profile_data
open scoped BigOperators
open MME MME.ReleasedGlobal MME.MoreAsymmetryExactSeed

theorem mme_released_global_owner3_mode2_compatibility_interior_mass_row3 : ∀ w : Word,
    ((([0, 0, 0, 0, 0, 2209346732822972612269111963979858500000000000000000000000, 0, 2209346732822972612269111963979858500000000000000000000000, 0, 0, 0, 2607847725611084732888853181209840669701488289500000000000, 0, 78509244079881991267653235435277141160597023421000000000000, 0, 2607847725611084732888853181209840669701488289500000000000, 0, 0, 0, 2607847747225203690698424828894332826051525640500000000000, 0, 2607847747225203690698424828894332826051525640500000000000, 0, 0, 0, 0, 0, 0, 0, 2607847725611084732888853181209840669701488289500000000000, 0, 78509244079881991267653235435277141160597023421000000000000, 0, 2607847725611084732888853181209840669701488289500000000000, 0, 0, 0, 78509247429048406280659798233197132847896948719000000000000, 0, 78509247429048406280659798233197132847896948719000000000000, 0, 0, 0, 0, 0, 2209342838074052992243298347337520500000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2607847747225203690698424828894332826051525640500000000000, 0, 2607847747225203690698424828894332826051525640500000000000, 0, 0, 0, 0, 0, 2209342838074052992243298347337520500000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (27 * (w 0).val + 9 * (w 1).val + 3 * (w 2).val + (w 3).val) 0 : ℕ) : ℚ) / 1000000000000000000000000000000000000000000000000000000000000 =
    ∑ s : Fin 45, if ¬ (((shape s).val 0).val = 0 ∨ ((shape s).val 1).val = 0) ∧ (shape s).val 2 = 3 then ((alpha 3 s * ((jointRows 3 s).map (fun a => if atom a.1 2 = w then a.2 else 0)).sum : ℕ) : ℚ) / (denominator : ℚ) ^ 5 else 0 := by sorry
