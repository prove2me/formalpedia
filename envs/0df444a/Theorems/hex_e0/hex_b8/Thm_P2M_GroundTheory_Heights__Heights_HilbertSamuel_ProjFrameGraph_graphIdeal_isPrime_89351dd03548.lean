-- Prove2me | Theorems.hex_e0.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_graphIdeal_isPrime_89351dd03548
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_graphIdeal_isPrime_89351dd03548
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:23:37.915571+00:00
-- url     : https://prove2.me/theorems/e0b8114f-cc2e-5d81-8f1d-58ae41045585
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Graph graph Ideal is Prime 89351dd03548: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Graph graph Ideal is Prime 89351dd0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Graph graph Ideal is Prime 89351dd03548 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Graph graph Ideal is Prime 89351dd03548 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ProjFrameGraphChart.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ProjFrameGraphChart.lean#L26-L29

import Mathlib
import Definitions.hex_74.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameGraphDeg
import Definitions.hex_00.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_QuotientMapImageZInjective
import Definitions.hex_3c.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ProjFrameGraphChart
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameGraph
variable {κ : Type} {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_graphIdeal_isPrime_89351dd03548 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
    (P : Ideal (MRing ι)) [P.IsPrime] (g : (Σ k, ι₂ k) → MRing ι) : (graphIdeal P g).IsPrime := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFrameGraph».«graphIdeal_isPrime» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_graphIdeal_isPrime_89351dd03548
