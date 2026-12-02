-- Prove2me | Theorems.hex_e2.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_sum_eq_zero_of_not_3b80e06fec17
-- name    : P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_sum_eq_zero_of_not_3b80e06fec17
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:29:38.609403+00:00
-- url     : https://prove2.me/theorems/e28264f0-aa3d-59f6-b086-fb1f8e3f0a67
-- title:
--   P2 M Ground Theory Heights  Heights Inter Swap Cycles Alt sum eq zero of not 3b80e06fec17: P2 M Ground Theory Heights  Heights Inter Swap Cycles Alt sum eq zero of not 3b80e06fec17
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Swap Cycles Alt sum eq zero of not 3b80e06fec17 construction uses the P2 M Ground Theory Heights  Heights Inter Swap Cycles Alt sum eq zero of not 3b80e06fec17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PSwapCycles.lean#L172-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PSwapCycles.lean#L172-L181

import Mathlib
import Definitions.hex_f0.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwapCyclesArith
import Definitions.hex_49.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwap
import Definitions.hex_06.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NotRelevantOfDimZero
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_9d.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSwapCycles
import Theorems.hex_1d.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_sum_eq_zero_of_not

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

theorem P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_sum_eq_zero_of_not_3b80e06fec17 {P U : Ideal (MRing ι)} [P.IsPrime] {s s' : MRing ι} {m : ℕ}
    (hP : ringKrullDim (MRing ι ⧸ P) = ((m + 2 : ℕ) : WithBot ℕ∞)) (hs : s ∉ P) (hs' : s' ∉ P)
    (hnc : ∀ W, W ∈ divSupp P s → W ∉ divSupp P s')
    (hU : ¬ (IsRelevant U ∧ U ∈ (P ⊔ Ideal.span {s} ⊔ Ideal.span {s'}).minimalPrimes)) :
    ∑ W ∈ (divSupp_finite P s).toFinset, divCycle P s W * divCycle W s' U = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«SwapCyclesAlt».«sum_eq_zero_of_not» := P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_sum_eq_zero_of_not_3b80e06fec17
