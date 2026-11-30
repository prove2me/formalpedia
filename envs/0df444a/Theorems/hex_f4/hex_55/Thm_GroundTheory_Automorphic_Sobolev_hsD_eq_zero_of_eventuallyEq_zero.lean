-- Prove2me | Theorems.hex_f4.hex_55.Thm_GroundTheory_Automorphic_Sobolev_hsD_eq_zero_of_eventuallyEq_zero
-- name    : GroundTheory.Automorphic.Sobolev.hsD_eq_zero_of_eventuallyEq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:29:38.270667+00:00
-- url     : https://prove2.me/theorems/f4555779-7116-42ab-ab89-ce5f8d98ced8
-- title:
--   Sobolev: hs D eq zero of eventually Eq zero
-- statement:
--   The Sobolev construction uses the hs D eq zero of eventually Eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L371-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L371-L374

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.hsD_eq_zero_of_eventuallyEq_zero {f : EuclideanSpace ℝ (Fin n) → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} (h : f =ᶠ[nhds x] fun _ ↦ 0) (k : ℕ) : hsD k f x = 0 := by sorry
