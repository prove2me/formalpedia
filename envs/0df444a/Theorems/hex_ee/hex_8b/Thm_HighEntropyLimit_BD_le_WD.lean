-- Prove2me | Theorems.hex_ee.hex_8b.Thm_HighEntropyLimit_BD_le_WD
-- name    : HighEntropyLimit.BD_le_WD
-- status  : Proved
-- author  : @LG
-- created : 2026-12-15T19:08:41.682832+00:00
-- url     : https://prove2.me/theorems/ee8b95cf-3430-57b6-8980-4242c9e3e5df
-- title:
--   Step — best approximation bounded by worst at its entropy
-- statement:
--   The best-approximation distance of any state is at most the worst approximation at its entropy: BD(ρ) ≤ WD(I(ρ)). A structural fact (ρ lies in its entropy fibre, and WD is the supremum over that fibre).
-- source:
--   https://assumptionsofphysics.org/problems/001-HighEntropyLimit

import Mathlib
import Definitions.hex_12.hex_66.Def_HighEntropyLimit_Setup

namespace HighEntropyLimit
open Filter Topology
theorem BD_le_WD (S : Setup) (ρ : S.DensityOp) :
    BD S ρ ≤ WD S (S.entropy ρ) := by sorry
end HighEntropyLimit
