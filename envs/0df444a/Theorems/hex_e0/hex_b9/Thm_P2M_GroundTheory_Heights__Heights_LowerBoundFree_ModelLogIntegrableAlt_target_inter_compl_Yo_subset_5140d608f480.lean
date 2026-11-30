-- Prove2me | Theorems.hex_e0.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelLogIntegrableAlt_target_inter_compl_Yo_subset_5140d608f480
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelLogIntegrableAlt_target_inter_compl_Yo_subset_5140d608f480
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:44.32893+00:00
-- url     : https://prove2.me/theorems/e0b9fda2-684f-5e40-af0b-dee1dee51a73
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Model Log Integrable Alt target inter compl Yo subset 5140d608f480: P2 M Ground Theory Heights  Heights Lower Bound Free Model Log Integrable Alt t
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Model Log Integrable Alt target inter compl Yo subset 5140d608f480 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Model Log Integrable Alt target inter compl Yo subset 5140d608f480 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PModelLogIntegrable.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PModelLogIntegrable.lean#L25-L32

import Mathlib
import Definitions.hex_ca.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelLogIntegrable
import Definitions.hex_2f.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelPtsIntegrable
import Definitions.hex_c6.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LogIntPoly
import Definitions.hex_d0.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelLogIntegrable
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm.A (coordDiv)
open GroundTheory.Heights₂.Heights.LowerBoundFree.ModelLogIntegrableAlt

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelLogIntegrableAlt_target_inter_compl_Yo_subset_5140d608f480 {D : ℕ} {X : Type*} [TopologicalSpace X]
    {A : ReciprocityTheory.AnForm.M.FinHolAtlas D X} (R : GroundTheory.Heights₂.Heights.Regular.RegChartData A) (j : Fin R.N) :
    (R.chart j).target ∩ (R.chart j).symm ⁻¹' R.Yoᶜ ⊆ coordDiv (R.S j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«ModelLogIntegrableAlt».«target_inter_compl_Yo_subset» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelLogIntegrableAlt_target_inter_compl_Yo_subset_5140d608f480
