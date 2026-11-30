-- Prove2me | solution 1 for mme_released_global_owner0_mode2_compatibility_yz_interior_mass_row6
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-24T00:38:50.708+00:00
-- url     : https://prove2.me/submissions/95b47bb2-73b4-44f6-a371-53aa44f27c13

import Definitions.hex_c8.hex_a3.Def_mme_released_global_profile_data
open scoped BigOperators
open MME MME.ReleasedGlobal MME.MoreAsymmetryExactSeed

/-- Exact rational table identity for the released outer profile. -/
theorem solution : ∀ w : Word,
    ((([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 259812754739137203187701269782404254652000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75230625684489640344036116805105435191490696000000000000, 0, 0, 0, 0, 0, 126823942793188451024710516095327750000000000000000000000, 0, 126823942793188451024710516095327750000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 259812754739137203187701269782404254652000000000000, 0, 0, 0, 0, 0, 126823942793188451024710516095327750000000000000000000000, 0, 126823942793188451024710516095327750000000000000000000000, 0, 0, 0, 259812001300072728059443356416402871144000000000000, 0, 75230420893244477137259324524331167194257712000000000000, 0, 259812001300072728059443356416402871144000000000000, 0, 0] : List ℕ).getD (27 * (w 0).val + 9 * (w 1).val + 3 * (w 2).val + (w 3).val) 0 : ℕ) : ℚ) / 1000000000000000000000000000000000000000000000000000000000000 =
    ∑ s : Fin 45, if ¬ (((shape s).val 0).val = 0 ∨ ((shape s).val 1).val = 0) ∧ (shape s).val 2 = 6 then ((alpha 0 s * ((jointRows 0 s).map (fun a => if atom a.1 2 = w then a.2 else 0)).sum : ℕ) : ℚ) / (denominator : ℚ) ^ 5 else 0 := by
  decide +kernel

#print axioms solution
