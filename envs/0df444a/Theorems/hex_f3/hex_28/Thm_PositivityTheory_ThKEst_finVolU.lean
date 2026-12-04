-- Prove2me | Theorems.hex_f3.hex_28.Thm_PositivityTheory_ThKEst_finVolU
-- name    : PositivityTheory.ThKEst.finVolU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:59:59.401549+00:00
-- url     : https://prove2.me/theorems/f328f039-6bed-5828-a78a-53af12d8093d
-- title:
--   Th KEst: fin Vol U
-- statement:
--   The Th KEst construction uses the fin Vol U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/FundamentalDomainFiniteVolume.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/FundamentalDomainFiniteVolume.lean#L93-L96

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_9c.hex_34.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitaryGroupFiniteVolume
import Definitions.hex_e5.hex_6e.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FundamentalDomainFiniteVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKEst.finVolU : FinVolU := by sorry
