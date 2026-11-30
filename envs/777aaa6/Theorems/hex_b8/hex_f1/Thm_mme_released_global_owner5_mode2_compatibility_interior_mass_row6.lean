-- Prove2me | Theorems.hex_b8.hex_f1.Thm_mme_released_global_owner5_mode2_compatibility_interior_mass_row6
-- name    : mme_released_global_owner5_mode2_compatibility_interior_mass_row6
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T03:28:34.824657+00:00
-- url     : https://prove2.me/theorems/b8f15b0f-da46-4500-a681-ed8dd5c9cd2e
-- title:
--   owner5 mode2 compatibility interior mass row6
-- statement:
--   For owner 5, mode 2, and coordinate pool 6, the stated integer table divided by 10^60 equals the sum of the released joint atom masses of each word in the indicated cells. Compatibility interior rows exclude the exact boundary predicate displayed in the statement.
-- source:
--   Exact released rational CW profile and joint atom counts.

import Definitions.hex_c8.hex_a3.Def_mme_released_global_profile_data
open scoped BigOperators
open MME MME.ReleasedGlobal MME.MoreAsymmetryExactSeed

theorem mme_released_global_owner5_mode2_compatibility_interior_mass_row6 : ∀ w : Word,
    ((([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 309532742359929968527589969464096013569000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75284539270974885052614011053837071807972862000000000000, 0, 0, 0, 0, 0, 126815582123756006844479657428947250000000000000000000000, 0, 126815582123756006844479657428947250000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 309532742359929968527589969464096013569000000000000, 0, 0, 0, 0, 0, 126815582123756006844479657428947250000000000000000000000, 0, 126815582123756006844479657428947250000000000000000000000, 0, 0, 0, 309364075425058099319644288439707525708000000000000, 0, 75244301440365517593331664761858120584948584000000000000, 0, 309364075425058099319644288439707525708000000000000, 0, 0] : List ℕ).getD (27 * (w 0).val + 9 * (w 1).val + 3 * (w 2).val + (w 3).val) 0 : ℕ) : ℚ) / 1000000000000000000000000000000000000000000000000000000000000 =
    ∑ s : Fin 45, if ¬ (((shape s).val 0).val = 0 ∨ ((shape s).val 1).val = 0) ∧ (shape s).val 2 = 6 then ((alpha 5 s * ((jointRows 5 s).map (fun a => if atom a.1 2 = w then a.2 else 0)).sum : ℕ) : ℚ) / (denominator : ℚ) ^ 5 else 0 := by sorry
