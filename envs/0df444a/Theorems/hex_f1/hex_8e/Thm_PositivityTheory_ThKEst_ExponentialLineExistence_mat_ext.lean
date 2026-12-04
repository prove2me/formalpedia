-- Prove2me | Theorems.hex_f1.hex_8e.Thm_PositivityTheory_ThKEst_ExponentialLineExistence_mat_ext
-- name    : PositivityTheory.ThKEst.ExponentialLineExistence.mat_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:05:43.564177+00:00
-- url     : https://prove2.me/theorems/f18ee0de-876d-5e2f-bff3-0ba4260f68b8
-- title:
--   Exponential Line Existence: mat ext
-- statement:
--   The Exponential Line Existence construction uses the mat ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LineEx.lean#L105-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LineEx.lean#L105-L112

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_99.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExtensionEmbeddingEvInfRealAd
import Definitions.hex_98.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_EqZeroOfPiInf
import Definitions.hex_9e.hex_87.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExistsAdelePiInf
import Definitions.hex_cd.hex_8b.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LineEx
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
open PositivityTheory.ThKEst.ExponentialLineExistence
open GlobalTheory.CompanionTheory.CMAdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : ℕ}

theorem PositivityTheory.ThKEst.ExponentialLineExistence.mat_ext (h : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) {u v : Matrix (Fin d) (Fin d) (AE F E)}
    (hf : ∀ c : AF F, evI F c = 0 → c • u = c • v) (e : ∀ w, u.map (piInf (τ w)) = v.map (piInf (τ w))) : u = v := by sorry
