-- Prove2me | Theorems.hex_ff.hex_30.Thm_GroundTheory_Automorphic_Sobolev_exists_add_eq_of_opBound_lt
-- name    : GroundTheory.Automorphic.Sobolev.exists_add_eq_of_opBound_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:24.467749+00:00
-- url     : https://prove2.me/theorems/ff3014b5-e58d-412e-8c81-28eebede2aaa
-- title:
--   Sobolev: exists add eq of op Bound lt
-- statement:
--   The Sobolev construction uses the exists add eq of op Bound lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L155-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L155-L182

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem GroundTheory.Automorphic.Sobolev.exists_add_eq_of_opBound_lt {K : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)} {s c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hK : OpBound K s s c) {z : 𝓢'(E, ℂ)} (hz : MemSobolev s 2 z) :
    ∃ v, MemSobolev s 2 v ∧ v + K v = z := by sorry
