-- Prove2me | Theorems.hex_de.hex_3d.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_const_mul_hsD_pdT
-- name    : GroundTheory.Automorphic.Sobolev.sqrt_sum_const_mul_hsD_pdT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:29:03.759471+00:00
-- url     : https://prove2.me/theorems/de3d78bd-b9c7-568b-8fba-30b128e4be09
-- title:
--   Sobolev: sqrt sum const mul hs D pd T
-- statement:
--   The Sobolev construction uses the sqrt sum const mul hs D pd T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L83-L86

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

theorem GroundTheory.Automorphic.Sobolev.sqrt_sum_const_mul_hsD_pdT {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u) {c : ℝ}
    (hc : 0 ≤ c) (j k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (∑ I : Fin k → Fin n, (c * hsD j (pdT I u) x) ^ 2) = c * hsD (j + k) u x := by sorry
