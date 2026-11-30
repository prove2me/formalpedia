-- Prove2me | Theorems.hex_f5.hex_ca.Thm_GroundTheory_Automorphic_Sobolev_bumpG_eq_one
-- name    : GroundTheory.Automorphic.Sobolev.bumpG_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:03:19.28383+00:00
-- url     : https://prove2.me/theorems/f5ca3334-855f-49b7-9646-5fe675b887b8
-- title:
--   Sobolev: bump G eq one
-- statement:
--   The Sobolev construction uses the bump G eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L44-L46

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

theorem GroundTheory.Automorphic.Sobolev.bumpG_eq_one (x₀ : E) {r R : ℝ} (hr : 0 < r) (hrR : r < R) {x : E}
    (hx : x ∈ Metric.closedBall x₀ r) : bumpG x₀ hr hrR x = 1 := by sorry
