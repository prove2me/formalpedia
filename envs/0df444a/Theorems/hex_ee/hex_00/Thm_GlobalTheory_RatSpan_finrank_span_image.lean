-- Prove2me | Theorems.hex_ee.hex_00.Thm_GlobalTheory_RatSpan_finrank_span_image
-- name    : GlobalTheory.RatSpan.finrank_span_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:56:20.488894+00:00
-- url     : https://prove2.me/theorems/ee009c1c-b8a4-4cd0-bae4-c20b308fb8a5
-- title:
--   Rat Span: finrank span image
-- statement:
--   The Rat Span construction uses the finrank span image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankSpanImage.lean#L60-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankSpanImage.lean#L60-L81

import Mathlib
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankSpanImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
open GlobalTheory GlobalTheory.RatSpan
variable {K K' V V' W : Type} [Field K] [Field K'] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K' V']
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {σ : K →+* ℂ} {σ' : K' →+* ℂ}

theorem GlobalTheory.RatSpan.finrank_span_image (j' : V' →ₛₗ[σ'] W) {ι' : Type} [Fintype ι'] (b' : Basis ι' K' V')
    (hb : LinearIndependent ℂ fun i => j' (b' i)) (X : Submodule K' V') :
    finrank ℂ (Submodule.span ℂ (j' '' X)) = finrank K' X := by sorry
