-- Prove2me | Theorems.hex_e1.hex_60.Thm_Molnar2026SmithRandomBallot_sharp_bound_seven
-- name    : Molnar2026SmithRandomBallot.sharp_bound_seven
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:52:35.363177+00:00
-- url     : https://prove2.me/theorems/e160bce7-13d3-5a20-b13f-d3622bfed4b3
-- title:
--   Corollary 5.5 (viii): sharpness at n = 7
-- statement:
--   With ballots a b c (three times), b c a (three times), c a b, the Smith set is {a, b, c} and a, b have probability 3/7 = (7 - 1)/(2 * 7).
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Corollary 5.5 (viii), proof, r = 3

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem sharp_bound_seven :
    let R : Profile (Fin 3) 7 := ![[0, 1, 2], [0, 1, 2], [0, 1, 2], [1, 2, 0], [1, 2, 0], [1, 2, 0],
      [2, 0, 1]]
    IsFullSmith R Finset.univ ∧ srb R Finset.univ 0 = 3/7 ∧ srb R Finset.univ 1 = 3/7 ∧
      ((7 : ℚ) - 1) / (2 * 7) = 3/7 := by sorry

end Molnar2026SmithRandomBallot
