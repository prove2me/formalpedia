-- Prove2me | Theorems.hex_ff.hex_d8.Thm_mme_released_global_owner2_mode2_word_mass_row7
-- name    : mme_released_global_owner2_mode2_word_mass_row7
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T01:40:02.327363+00:00
-- url     : https://prove2.me/theorems/ffd8e6a8-da7e-4816-b009-eff0e27d6e82
-- title:
--   owner2 mode2 word mass row7
-- statement:
--   For owner 2, mode 2, and coordinate pool 7, the stated integer table divided by 10^60 equals the sum of the released joint atom masses of each word in the indicated cells. These are the masses used by the word entropy certificate.
-- source:
--   Exact released rational CW profile and joint atom counts.

import Definitions.hex_c8.hex_a3.Def_mme_released_global_profile_data
open scoped BigOperators
open MME MME.ReleasedGlobal MME.MoreAsymmetryExactSeed

theorem mme_released_global_owner2_mode2_word_mass_row7 : ∀ w : Word,
    ((([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8261714750000000000000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8261714750000000000000000000000000000000000000000000000, 0, 0, 0, 0, 0, 8261714750000000000000000000000000000000000000000000000, 0, 8261714750000000000000000000000000000000000000000000000, 0] : List ℕ).getD (27 * (w 0).val + 9 * (w 1).val + 3 * (w 2).val + (w 3).val) 0 : ℕ) : ℚ) / 1000000000000000000000000000000000000000000000000000000000000 =
    ∑ s : Fin 45, if (shape s).val 2 = 7 then ((alpha 2 s * ((jointRows 2 s).map (fun a => if atom a.1 2 = w then a.2 else 0)).sum : ℕ) : ℚ) / (denominator : ℚ) ^ 5 else 0 := by sorry
