-- Prove2me | Theorems.hex_f0.hex_92.Thm_GlobalTheory_FGDepth_InertBound_content_le_detDepth_add
-- name    : GlobalTheory.FGDepth.InertBound.content_le_detDepth_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T12:59:18.574275+00:00
-- url     : https://prove2.me/theorems/f0928df2-c54d-5d31-9a1b-af8820bb4013
-- title:
--   Inert Bound: content le det Depth add
-- statement:
--   The Inert Bound construction uses the content le det Depth add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContentLeDetDepthAdd.lean#L151-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContentLeDetDepthAdd.lean#L151-L299

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_7c.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtBasisMapGood
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TypicalBasisCoordinates
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ChainLemmaMultivariatePowerSeriesCoordinateForm
import Definitions.hex_71.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBasisChangeInvariaStatement
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthIntegralCoordinatesStatement
import Definitions.hex_a0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeFormalGroupDeterminantPowDepthOfRadiiStatement
import Definitions.hex_00.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTypicalCurveBasisAdaptedToSaturatedFrameStatement
import Definitions.hex_cd.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdGeExpOfLogSumTwoRadiiStatement
import Definitions.hex_c4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContentLeDetDepthAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.InertBound
open GlobalTheory.ChainCoord

theorem GlobalTheory.FGDepth.InertBound.content_le_detDepth_add :
    ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (p : ℕ),
      p.Prime → v (p : C) = 1 → ∀ (d h : ℕ), 0 < h → ∀ (ty : Fin d → ZMod h) (G : LogFGL v d),
        MuAction G p h ty → ∀ (τ : ZMod h) (j i c : ℕ),
          (Finset.univ.filter fun a => ty a = τ + 1).card ≤ j →
          ∀ u : Fin i → Fin d → C, IsSatFrame v u → (∀ a e, ty e ≠ τ → u a e = 0) →
            content v (detPow C i c) ≤ detDepth G u c +
              ((2 * i * c / ((p : ℝ) * (p - 1)) + 2 * j * c / ((p : ℝ) - 1) : ℝ) : EReal) := by sorry
