-- Prove2me | solution 1 for mme_released_global_owner1_mode2_compatibility_interior_mass_row6
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-24T01:22:08.528578+00:00
-- url     : https://prove2.me/submissions/44fc2b16-8ffd-414f-af26-edf95dd04006

import Definitions.hex_c8.hex_a3.Def_mme_released_global_profile_data
open scoped BigOperators
open MME MME.ReleasedGlobal MME.MoreAsymmetryExactSeed

/-- The released rational table agrees with the joint atom masses. -/
theorem solution : ∀ w : Word,
    ((([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 82369389038992754428925086352514787572000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75181534652541431785700603207597294970424856000000000000, 0, 0, 0, 0, 0, 126666624779324116260816588867073000000000000000000000000, 0, 126666624779324116260816588867073000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 82369389038992754428925086352514787572000000000000, 0, 0, 0, 0, 0, 126666624779324116260816588867073000000000000000000000000, 0, 126666624779324116260816588867073000000000000000000000000, 0, 0, 0, 82960815071453552953875839540887118366000000000000, 0, 75721573569753882278418275722258918225763268000000000000, 0, 82960815071453552953875839540887118366000000000000, 0, 0] : List ℕ).getD (27 * (w 0).val + 9 * (w 1).val + 3 * (w 2).val + (w 3).val) 0 : ℕ) : ℚ) / 1000000000000000000000000000000000000000000000000000000000000 =
    ∑ s : Fin 45, if ¬ (((shape s).val 0).val = 0 ∨ ((shape s).val 1).val = 0) ∧ (shape s).val 2 = 6 then ((alpha 1 s * ((jointRows 1 s).map (fun a => if atom a.1 2 = w then a.2 else 0)).sum : ℕ) : ℚ) / (denominator : ℚ) ^ 5 else 0 := by
  decide +kernel

#print axioms solution
