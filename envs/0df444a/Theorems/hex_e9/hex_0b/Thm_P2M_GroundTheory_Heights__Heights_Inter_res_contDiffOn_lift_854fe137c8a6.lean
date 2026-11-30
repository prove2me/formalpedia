-- Prove2me | Theorems.hex_e9.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_Inter_res_contDiffOn_lift_854fe137c8a6
-- name    : P2M_GroundTheory_Heights__Heights_Inter_res_contDiffOn_lift_854fe137c8a6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T15:52:10.199965+00:00
-- url     : https://prove2.me/theorems/e90bd7ba-31c3-4448-af63-5373e474779f
-- title:
--   P2 M Ground Theory Heights  Heights Inter res cont Diff On lift 854fe137c8a6: P2 M Ground Theory Heights  Heights Inter res cont Diff On lift 854fe137c8a6
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter res cont Diff On lift 854fe137c8a6 construction uses the P2 M Ground Theory Heights  Heights Inter res cont Diff On lift 854fe137c8a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/UnitChartOperator.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/UnitChartOperator.lean#L45-L48

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_00.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_UnitChartOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.AnForm.M Filter Topology
open scoped ContDiff
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P : Ideal (GroundTheory.Heights₂.Heights.NumbersDVR.MRing ι ℂ)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Inter_res_contDiffOn_lift_854fe137c8a6 (R : Res ι P e) (x : R.R.M) (j : Fin R.atlas.n) :
    ContDiffOn ℝ ∞ (fun y => R.liftAt x ((R.atlas.chart j).symm y))
      ((R.atlas.chart j).target ∩ (R.atlas.chart j).symm ⁻¹' R.R.src (R.idx x)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«res_contDiffOn_lift» := P2M_GroundTheory_Heights__Heights_Inter_res_contDiffOn_lift_854fe137c8a6
