-- Prove2me | Theorems.hex_fa.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_C_mul_X_not_mem_dualIdeal_279e89a83a91
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_C_mul_X_not_mem_dualIdeal_279e89a83a91
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:05:48.328496+00:00
-- url     : https://prove2.me/theorems/fa6bda99-9038-5d7a-b99a-37ed3a0f0fd9
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle C mul X not mem dual Ideal 279e89a83a91: P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle C mul X not mem dual Ideal 279e89a8
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle C mul X not mem dual Ideal 279e89a83a91 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle C mul X not mem dual Ideal 279e89a83a91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L104-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L104-L114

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_C_mul_X_not_mem_dualIdeal_279e89a83a91 (b' : Module.Basis T ℤ (dualLattice F')) {c : ℤ} (hc : c ≠ 0) (t : T) :
    (C c * X ⟨(), t⟩ : MRing (dualBlocks T)) ∉ dualIdeal b' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCycle».«C_mul_X_not_mem_dualIdeal» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_C_mul_X_not_mem_dualIdeal_279e89a83a91
