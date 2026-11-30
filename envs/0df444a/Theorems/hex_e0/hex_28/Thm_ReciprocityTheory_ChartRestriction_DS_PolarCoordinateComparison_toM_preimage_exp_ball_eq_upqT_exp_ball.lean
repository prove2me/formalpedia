-- Prove2me | Theorems.hex_e0.hex_28.Thm_ReciprocityTheory_ChartRestriction_DS_PolarCoordinateComparison_toM_preimage_exp_ball_eq_upqT_exp_ball
-- name    : ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison.toM_preimage_exp_ball_eq_upqT_exp_ball
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:54:41.480874+00:00
-- url     : https://prove2.me/theorems/e028cba0-9004-558c-a8cb-1a360690c0e3
-- title:
--   Polar Coordinate Comparison: to M preimage exp ball eq upq T exp ball
-- statement:
--   The Polar Coordinate Comparison construction uses the to M preimage exp ball eq upq T exp ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/BridgeA.lean#L182-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/BridgeA.lean#L182-L203

import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_11.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_IntegralGaussEOmPhiOmE
import Definitions.hex_a6.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_BridgeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison
variable {N : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison.toM_preimage_exp_ball_eq_upqT_exp_ball (N : ℕ) (r : ℝ) :
    (iso N) ⁻¹' {k : UNgrp N | ∃ x ∈ uToLie ⁻¹' Formalism.BasicNotions.ballU N 0 r, toM k = NormedSpace.exp (skMat x)} =
      {g | ∃ X ∈ Formalism.BasicNotions.ballU N 0 r, Formalism.BasicNotions.UpqT.mat g =
        NormedSpace.exp (X : Matrix (Fin N ⊕ Fin 0) (Fin N ⊕ Fin 0) ℂ)} := by sorry
