-- Prove2me | Theorems.hex_fb.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_aeval_mul_blockScale_of_isMultiHomog_32677cb6daf5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_aeval_mul_blockScale_of_isMultiHomog_32677cb6daf5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:44:53.47313+00:00
-- url     : https://prove2.me/theorems/fbb92a7a-bff7-5bd5-876f-a995164ff928
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel aeval mul block Scale of is Multi Homog 32677cb6daf5: P2 M Ground Theory Heights  Heights Hilbert Samuel aeval mul block Scale of is Multi Homog 3267
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel aeval mul block Scale of is Multi Homog 32677cb6daf5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel aeval mul block Scale of is Multi Homog 32677cb6daf5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartPrimePowerInverse.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartPrimePowerInverse.lean#L12-L24

import Mathlib
import Definitions.hex_79.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartPrimePowerInverse
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeNull
import Definitions.hex_eb.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartPrimePowerInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_aeval_mul_blockScale_of_isMultiHomog_32677cb6daf5 {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
    {Ω : Type*} [CommRing Ω] {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (t : K → Ω)
    (y : (Σ k, ι k) → Ω) :
    aeval (fun p => y p * t p.1) f = aeval y f * ∏ k, t k ^ a k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«aeval_mul_blockScale_of_isMultiHomog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_aeval_mul_blockScale_of_isMultiHomog_32677cb6daf5
