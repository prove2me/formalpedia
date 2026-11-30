-- Prove2me | Theorems.hex_ee.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_mul_mem_second_4fc173169fd9
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_mul_mem_second_4fc173169fd9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:40:51.259949+00:00
-- url     : https://prove2.me/theorems/eed8caa9-cf99-5a19-b840-dfe228665406
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle mul mem second 4fc173169fd9: P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle mul mem second 4fc173169fd9
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle mul mem second 4fc173169fd9 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle mul mem second 4fc173169fd9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L138-L140

import Mathlib
import Definitions.hex_b6.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcReduced
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_40.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCycle
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F' : HermLattice K i} {T : Type} [Fintype T]
  [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_mul_mem_second_4fc173169fd9 (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ) (l t : T) :
    graphSecond l * (C (a t) * graphFirst t) ∈ stackedGraph b' a ⊔ Ideal.span {graphSecond t} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCycle».«mul_mem_second» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_mul_mem_second_4fc173169fd9
