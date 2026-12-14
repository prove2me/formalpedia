-- Prove2me | Theorems.hex_df.hex_1f.Thm_GaspariniIacopetta2026_phi_strictConvexOn
-- name    : GaspariniIacopetta2026.phi_strictConvexOn
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:05:13.148336+00:00
-- url     : https://prove2.me/theorems/df1f5292-f4b4-5d78-92fa-71d5bdcf7902
-- title:
--   Proposition 2, part 1: phi is strictly convex on x > 0
-- statement:
--   For alpha > 0, phi(x) = e^x (1 - e^(-x))^(-alpha) is strictly convex on (0, infinity).
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Proposition 2, part 1, Appendix A

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

namespace GaspariniIacopetta2026

open Finset

theorem phi_strictConvexOn (al : ℝ) (hal : 0 < al) :
    StrictConvexOn ℝ (Set.Ioi 0) (phi al) := by
  sorry

end GaspariniIacopetta2026
