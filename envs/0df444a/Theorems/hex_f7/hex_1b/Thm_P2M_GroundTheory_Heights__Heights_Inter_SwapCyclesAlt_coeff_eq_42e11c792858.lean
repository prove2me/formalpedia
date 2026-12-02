-- Prove2me | Theorems.hex_f7.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_coeff_eq_42e11c792858
-- name    : P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_coeff_eq_42e11c792858
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T01:34:00.557151+00:00
-- url     : https://prove2.me/theorems/f71b2f19-0977-4e3b-895a-6b4f494f3229
-- title:
--   P2 M Ground Theory Heights  Heights Inter Swap Cycles Alt coeff eq 42e11c792858: P2 M Ground Theory Heights  Heights Inter Swap Cycles Alt coeff eq 42e11c792858
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Swap Cycles Alt coeff eq 42e11c792858 construction uses the P2 M Ground Theory Heights  Heights Inter Swap Cycles Alt coeff eq 42e11c792858 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PSwapCycles.lean#L229-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PSwapCycles.lean#L229-L261

import Mathlib
import Definitions.hex_f0.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwapCyclesArith
import Definitions.hex_49.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwap
import Definitions.hex_06.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NotRelevantOfDimZero
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_9d.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSwapCycles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
  ReciprocityTheory.ChartRestriction.G.AI.I1.SwapLoc
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.SwapCyclesAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_coeff_eq_42e11c792858 (hlen2 : LocalLengthMultiplicativity.{0}) {P U : Ideal (MRing ι)} [P.IsPrime] {s s' : MRing ι}
    {m : ℕ} (hP : ringKrullDim (MRing ι ⧸ P) = ((m + 2 : ℕ) : WithBot ℕ∞)) (hs : s ∉ P)
    (hs' : s' ∉ P) (hnc : ∀ W, W ∈ divSupp P s → W ∉ divSupp P s') :
    ∑ W ∈ (divSupp_finite P s).toFinset, divCycle P s W * divCycle W s' U =
      ∑ W ∈ (divSupp_finite P s').toFinset, divCycle P s' W * divCycle W s U := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«SwapCyclesAlt».«coeff_eq» := P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_coeff_eq_42e11c792858
