-- Prove2me | Theorems.hex_e8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_pow_mem_8ee4947b8e40
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_pow_mem_8ee4947b8e40
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:55.632117+00:00
-- url     : https://prove2.me/theorems/e88d0857-1844-5a0b-b630-9eb78ebee477
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog pow mem 8ee4947b8e40: P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog pow mem 8ee4947b8e40
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog pow mem 8ee4947b8e40 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Span Step Homog pow mem 8ee4947b8e40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSpanStepHomog.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSpanStepHomog.lean#L31-L35

import Mathlib
import Definitions.hex_e9.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSpanStepHomog
import Definitions.hex_76.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSpanStepLocal
import Definitions.hex_41.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSpanStepHomog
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SpanStepHomog
variable {K : Type} [Fintype K] {ι : K → Type} {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_pow_mem_8ee4947b8e40 {y : (Σ k, ι k) → Ω} {a : K → ℤ} {v : Ω} (hv : v ∈ chartLat y a 1) (e : ℕ) :
    v ^ e ∈ chartLat y a e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SpanStepHomog».«pow_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_pow_mem_8ee4947b8e40
