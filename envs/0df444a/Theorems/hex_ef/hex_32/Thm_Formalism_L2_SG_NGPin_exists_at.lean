-- Prove2me | Theorems.hex_ef.hex_32.Thm_Formalism_L2_SG_NGPin_exists_at
-- name    : Formalism.L2.SG.NGPin.exists_at
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:11:01.695408+00:00
-- url     : https://prove2.me/theorems/ef329157-53f4-537a-8261-25f536b2c665
-- title:
--   NGPin: exists at
-- statement:
--   The NGPin construction uses the exists at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StepPinExistsOfPlace.lean#L440-L475
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StepPinExistsOfPlace.lean#L440-L475

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FlagExtensionRegularity
import Definitions.hex_6d.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
import Definitions.hex_01.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_WeilIndicatorMeasures_MeasurableUnitMulIndicator
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_99.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepPinExistsOfPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGPin
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word)

theorem Formalism.L2.SG.NGPin.exists_at (hP : PinHaarEx) (γ : X.B.I.Ginf) :
    ∃ ν : Measure X.B.I.Ginf, (RegX X u u' γ → ν = Formalism.L2.SG.ProjRows.muInf X.B.I) ∧
      (∃ μR, IsHaarOnSet X.B.I (StInf X u u' γ) μR ∧ IsQuotMeasS X.B.I μR ν) ∧
      ∀ w : Point D.host.E (D.R.rS + 1), (∃ g, IsPtRep X u u' w g) → gamW X u u' w = γ →
        ∃ μR, IsHaarOnSet X.B.I (StInf X u u' γ) μR ∧ IsQuotMeasS X.B.I μR ν ∧
          μR.map (stCoord X u' w γ) = muStab X w := by sorry
