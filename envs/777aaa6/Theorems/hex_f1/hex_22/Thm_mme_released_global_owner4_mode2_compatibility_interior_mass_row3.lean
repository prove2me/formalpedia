-- Prove2me | Theorems.hex_f1.hex_22.Thm_mme_released_global_owner4_mode2_compatibility_interior_mass_row3
-- name    : mme_released_global_owner4_mode2_compatibility_interior_mass_row3
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T02:58:27.431779+00:00
-- url     : https://prove2.me/theorems/f1228d2e-3264-4401-b121-0c53f03c7142
-- title:
--   owner4 mode2 compatibility interior mass row3
-- statement:
--   For owner 4, mode 2, and coordinate pool 3, the stated integer table divided by 10^60 equals the sum of the released joint atom masses of each word in the indicated cells. Compatibility interior rows exclude the exact boundary predicate displayed in the statement.
-- source:
--   Exact released rational CW profile and joint atom counts.

import Definitions.hex_c8.hex_a3.Def_mme_released_global_profile_data
open scoped BigOperators
open MME MME.ReleasedGlobal MME.MoreAsymmetryExactSeed

theorem mme_released_global_owner4_mode2_compatibility_interior_mass_row3 : ∀ w : Word,
    ((([0, 0, 0, 0, 0, 2209016128256966479213906131776211000000000000000000000000, 0, 2209016128256966479213906131776211000000000000000000000000, 0, 0, 0, 2610114761594995811977095659718776543248052007500000000000, 0, 78504961450914019615617069302653563913503895985000000000000, 0, 2610114761594995811977095659718776543248052007500000000000, 0, 0, 0, 2610115020364574978883918445776262728555662083000000000000, 0, 2610115020364574978883918445776262728555662083000000000000, 0, 0, 0, 0, 0, 0, 0, 2610114761594995811977095659718776543248052007500000000000, 0, 78504961450914019615617069302653563913503895985000000000000, 0, 2610114761594995811977095659718776543248052007500000000000, 0, 0, 0, 78504936009033552738497732731711008542888675834000000000000, 0, 78504936009033552738497732731711008542888675834000000000000, 0, 0, 0, 0, 0, 2209049647876319584949263622869138000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2610115020364574978883918445776262728555662083000000000000, 0, 2610115020364574978883918445776262728555662083000000000000, 0, 0, 0, 0, 0, 2209049647876319584949263622869138000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (27 * (w 0).val + 9 * (w 1).val + 3 * (w 2).val + (w 3).val) 0 : ℕ) : ℚ) / 1000000000000000000000000000000000000000000000000000000000000 =
    ∑ s : Fin 45, if ¬ (((shape s).val 0).val = 0 ∨ ((shape s).val 1).val = 0) ∧ (shape s).val 2 = 3 then ((alpha 4 s * ((jointRows 4 s).map (fun a => if atom a.1 2 = w then a.2 else 0)).sum : ℕ) : ℚ) / (denominator : ℚ) ^ 5 else 0 := by sorry
