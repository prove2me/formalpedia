-- Prove2me | Theorems.hex_e8.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_le_mul_of_le_af744ded4352
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_le_mul_of_le_af744ded4352
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:06:34.265091+00:00
-- url     : https://prove2.me/theorems/e8bdf55d-1d94-498d-af9c-753bf5f22f44
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit m Int le mul of le af744ded4352: P2 M Ground Theory Heights  Heights Analytic Limit m Int le mul of le af744ded4352
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit m Int le mul of le af744ded4352 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit m Int le mul of le af744ded4352 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOnTargetOfMIntegrable.lean#L44-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOnTargetOfMIntegrable.lean#L44-L70

import Mathlib
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_8a.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_IntegrableOnTargetOfMIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot ChartPartition mInt MIntegrable integralWith locDens)
variable {e : ℕ} {X : Type*} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_le_mul_of_le_af744ded4352 [CompactSpace X] (A : FinHolAtlas e X) (Φ : Fin e → LocPot X) (V : Set X)
    {f g : X → ℝ} {c : ℝ} (hg : MIntegrable A Φ g)
    (hdens : ∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∈ V → 0 ≤ locDens A Φ j y)
    (hf0 : ∀ x, 0 ≤ f x) (hfV : ∀ x ∉ V, f x = 0) (hgV : ∀ x ∉ V, g x = 0)
    (hfg : ∀ x ∈ V, f x ≤ c * g x) : mInt A Φ f ≤ c * mInt A Φ g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«mInt_le_mul_of_le» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_le_mul_of_le_af744ded4352
