-- Prove2me | Theorems.hex_f2.hex_4f.Thm_GlobalTheory_FGDepth_Coord_hs0
-- name    : GlobalTheory.FGDepth.Coord.hs0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:59:36.860795+00:00
-- url     : https://prove2.me/theorems/f24f23c9-5b6e-40d6-8b37-8b2fbd37b10a
-- title:
--   Coord: hs0
-- statement:
--   The Coord construction uses the hs0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentialOperatorDepthIntegralCoordinates.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentialOperatorDepthIntegralCoordinates.lean#L15-L16

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_db.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthIntegralCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.Coord
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
noncomputable section
variable {C : Type} [Field C]

theorem GlobalTheory.FGDepth.Coord.hs0 {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ C}
    (h : ∀ s, constantCoeff (a s) = 0) : HasSubst a := by sorry
