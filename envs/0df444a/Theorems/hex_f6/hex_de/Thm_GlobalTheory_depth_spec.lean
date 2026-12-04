-- Prove2me | Theorems.hex_f6.hex_de.Thm_GlobalTheory_depth_spec
-- name    : GlobalTheory.depth_spec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:13:40.923452+00:00
-- url     : https://prove2.me/theorems/f6de5c3d-fd8e-59ae-995d-9e9c84e61baf
-- title:
--   Global Theory: depth spec
-- statement:
--   The Global Theory construction uses the depth spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LeastPowerDepthSpec.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LeastPowerDepthSpec.lean#L8-L24

import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_32.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LeastPowerDepthSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory

theorem GlobalTheory.depth_spec : ∀ {D : D7} (L : SizeData₂ D) (_ : ParameterChoice' D L) (l : ℕ), 11 ≤ l →
    LevelStarExponents.lA L ≤ ((l : ℝ) - 1) ^ depth L l ∧ 2 * depth L l + 2 ≤ D.host.Lw ∧
      ((l : ℝ) < LevelStarExponents.lA L → 2 ≤ depth L l) := by sorry
