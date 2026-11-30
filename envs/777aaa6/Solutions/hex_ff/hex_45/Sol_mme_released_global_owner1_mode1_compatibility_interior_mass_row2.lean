-- Prove2me | solution 1 for mme_released_global_owner1_mode1_compatibility_interior_mass_row2
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-24T01:17:17.435836+00:00
-- url     : https://prove2.me/submissions/3cc76975-c22b-4a06-a9f5-ab1bc8f7b257

import Definitions.hex_c8.hex_a3.Def_mme_released_global_profile_data
open scoped BigOperators
open MME MME.ReleasedGlobal MME.MoreAsymmetryExactSeed

/-- The released rational table agrees with the joint atom masses. -/
theorem solution : ∀ w : Word,
    ((([0, 0, 1729090746218829963065782533138162627455489280000000000000, 0, 49753391105555242365588460551991309745089021440000000000000, 0, 1729090746195119352089782533138162627455489280000000000000, 0, 0, 0, 45668208025694161402840999751066515250000000000000000000000, 0, 45668208027115810119276999751066515250000000000000000000000, 0, 0, 0, 0, 0, 1729090536405350912884198739706126807016130545000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45668208026830788816502999751066515250000000000000000000000, 0, 45668208026808066147650999751066515250000000000000000000000, 0, 0, 0, 0, 0, 49753482018855255087755577898054050385967738910000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1729090536321375832344198739706126807016130545000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (27 * (w 0).val + 9 * (w 1).val + 3 * (w 2).val + (w 3).val) 0 : ℕ) : ℚ) / 1000000000000000000000000000000000000000000000000000000000000 =
    ∑ s : Fin 45, if ¬ (((shape s).val 2).val = 0) ∧ (shape s).val 1 = 2 then ((alpha 1 s * ((jointRows 1 s).map (fun a => if atom a.1 1 = w then a.2 else 0)).sum : ℕ) : ℚ) / (denominator : ℚ) ^ 5 else 0 := by
  decide +kernel

#print axioms solution
