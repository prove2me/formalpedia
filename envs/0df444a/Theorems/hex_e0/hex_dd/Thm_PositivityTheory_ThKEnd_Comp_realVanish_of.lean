-- Prove2me | Theorems.hex_e0.hex_dd.Thm_PositivityTheory_ThKEnd_Comp_realVanish_of
-- name    : PositivityTheory.ThKEnd.Comp.realVanish_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:33:56.572906+00:00
-- url     : https://prove2.me/theorems/e0dda619-554b-522a-b5ed-d2d7276eb8a6
-- title:
--   Comp: real Vanish of
-- statement:
--   The Comp construction uses the real Vanish of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/RealVanishOf.lean#L60-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/RealVanishOf.lean#L60-L112

import Definitions.hex_3d.hex_69.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_ConeIntegralFactorisation
import Definitions.hex_96.hex_9c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_FockActionFirstEq
import Definitions.hex_48.hex_c0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsCharNe
import Definitions.hex_1d.hex_3f.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_RealVanishOf
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Comp
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG PositivityTheory.ThKF GlobalTheory.RealLift Formalism.BasicNotions.TH
open scoped Classical

theorem PositivityTheory.ThKEnd.Comp.realVanish_of (hA : ArchOp) (hD : PolDense) (hFr : FrameEx) (hFo : FockEx) (hL : LineEx) (hP : PolRange) (hLie : LieFirst) :
    RealVanish := by sorry
