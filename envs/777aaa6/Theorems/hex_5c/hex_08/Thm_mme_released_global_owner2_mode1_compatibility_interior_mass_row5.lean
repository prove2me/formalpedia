-- Prove2me | Theorems.hex_5c.hex_08.Thm_mme_released_global_owner2_mode1_compatibility_interior_mass_row5
-- name    : mme_released_global_owner2_mode1_compatibility_interior_mass_row5
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T01:42:34.443982+00:00
-- url     : https://prove2.me/theorems/5c089693-7c9a-443c-ac16-6d806811c15d
-- title:
--   owner2 mode1 compatibility interior mass row5
-- statement:
--   For owner 2, mode 1, and coordinate pool 5, the stated integer table divided by 10^60 equals the sum of the released joint atom masses of each word in the indicated cells. Compatibility interior rows exclude the exact boundary predicate displayed in the statement.
-- source:
--   Exact released rational CW profile and joint atom counts.

import Definitions.hex_c8.hex_a3.Def_mme_released_global_profile_data
open scoped BigOperators
open MME MME.ReleasedGlobal MME.MoreAsymmetryExactSeed

theorem mme_released_global_owner2_mode1_compatibility_interior_mass_row5 : ∀ w : Word,
    ((([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114152991110863504866778996826422500000000000000000000000, 0, 0, 0, 0, 0, 136736120735032183077246419026750001980856156000000000000, 0, 136736120716024819741246419026750001980856156000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114152991438740522412778996826422500000000000000000000000, 0, 0, 0, 0, 0, 5662551392462246613029709958881943996038287688000000000000, 0, 5662551400036680902425709958881943996038287688000000000000, 0, 0, 0, 136736115256898392933416256280596114927297044500000000000, 0, 5662551469049651078353027600339182270145405911000000000000, 0, 136736115256898392933416256280596114927297044500000000000, 0, 0, 0, 0, 0, 0, 0, 136736120716024819741246419026750001980856156000000000000, 0, 136736120716024819741246419026750001980856156000000000000, 0, 0, 0, 136736115247394711265416256280596114927297044500000000000, 0, 5662551468997380829179027600339182270145405911000000000000, 0, 136736115256898392933416256280596114927297044500000000000, 0, 0, 0, 114152546992116327015158093337759000000000000000000000000, 0, 114152547011123690351158093337759000000000000000000000000, 0, 0, 0, 0, 0] : List ℕ).getD (27 * (w 0).val + 9 * (w 1).val + 3 * (w 2).val + (w 3).val) 0 : ℕ) : ℚ) / 1000000000000000000000000000000000000000000000000000000000000 =
    ∑ s : Fin 45, if ¬ (((shape s).val 2).val = 0) ∧ (shape s).val 1 = 5 then ((alpha 2 s * ((jointRows 2 s).map (fun a => if atom a.1 1 = w then a.2 else 0)).sum : ℕ) : ℚ) / (denominator : ℚ) ^ 5 else 0 := by sorry
