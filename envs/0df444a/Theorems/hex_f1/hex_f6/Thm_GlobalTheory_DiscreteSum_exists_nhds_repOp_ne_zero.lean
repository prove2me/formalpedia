-- Prove2me | Theorems.hex_f1.hex_f6.Thm_GlobalTheory_DiscreteSum_exists_nhds_repOp_ne_zero
-- name    : GlobalTheory.DiscreteSum.exists_nhds_repOp_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:22:46.82148+00:00
-- url     : https://prove2.me/theorems/f1f661d3-08eb-58c3-accc-e0ff4da25e5f
-- title:
--   Discrete Sum: exists nhds rep Op ne zero
-- statement:
--   The Discrete Sum construction uses the exists nhds rep Op ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean#L228-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean#L228-L247

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult Filter ContinuousLinearMap Module.End
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.DiscreteSum
variable {G K H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ρ : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)} {W : Submodule ℂ K}

theorem GlobalTheory.DiscreteSum.exists_nhds_repOp_ne_zero [MeasurableSpace G] [OpensMeasurableSpace G] (μ : MeasureTheory.Measure G)
    [MeasureTheory.IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (hρ : IsUnitaryRep ρ) {v : K} (hv : v ≠ 0) :
    ∃ N ∈ 𝓝 (1 : G), ∀ φ : G → ℝ, Continuous φ → HasCompactSupport φ → 0 ≤ φ → φ 1 ≠ 0 → Function.support φ ⊆ N →
      repOp ρ μ (fun g => (φ g : ℂ)) v ≠ 0 := by sorry
