-- Prove2me | Theorems.hex_f0.hex_93.Thm_GlobalTheory_CompanionTheory_RealAdeleComponent_extensionEmbedding_evInf_realAd
-- name    : GlobalTheory.CompanionTheory.RealAdeleComponent.extensionEmbedding_evInf_realAd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:03:52.150082+00:00
-- url     : https://prove2.me/theorems/f0939bbe-2efe-513d-ad29-9d9da3c69871
-- title:
--   Real Adele Component: extension Embedding ev Inf real Ad
-- statement:
--   The Real Adele Component construction uses the extension Embedding ev Inf real Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/ExtensionEmbeddingEvInfRealAd.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/ExtensionEmbeddingEvInfRealAd.lean#L12-L27

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_99.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExtensionEmbeddingEvInfRealAd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealAdeleComponent
open scoped TensorProduct
open GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels

theorem GlobalTheory.CompanionTheory.RealAdeleComponent.extensionEmbedding_evInf_realAd {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (t : ℝ) :
    InfinitePlace.Completion.extensionEmbedding w (evInf F w (realAd F t)) = (t : ℂ) := by sorry
