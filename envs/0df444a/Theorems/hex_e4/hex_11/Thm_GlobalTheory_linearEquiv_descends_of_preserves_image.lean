-- Prove2me | Theorems.hex_e4.hex_11.Thm_GlobalTheory_linearEquiv_descends_of_preserves_image
-- name    : GlobalTheory.linearEquiv_descends_of_preserves_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:03:00.435015+00:00
-- url     : https://prove2.me/theorems/e41166fc-1aac-4dc2-9b5b-44fa08cee4ae
-- title:
--   Global Theory: linear Equiv descends of preserves image
-- statement:
--   The Global Theory construction uses the linear Equiv descends of preserves image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LinearEquivDescendsOfPreservesImage.lean#L5-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LinearEquivDescendsOfPreservesImage.lean#L5-L56

import Mathlib
import Definitions.hex_0b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinearEquivDescendsOfPreservesImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.linearEquiv_descends_of_preserves_image {K : Type} [Field K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (f : K →+* ℂ) (u : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (h : ∀ v : ι → K, ∃ v' : ι → K, u (fun i => f (v i)) = fun i => f (v' i)) :
    ∃ g : (ι → K) ≃ₗ[K] (ι → K), (∀ v, u (fun i => f (v i)) = fun i => f (g v i)) ∧
      LinearMap.det (u : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) =
        f (LinearMap.det (g : (ι → K) →ₗ[K] (ι → K))) := by sorry
