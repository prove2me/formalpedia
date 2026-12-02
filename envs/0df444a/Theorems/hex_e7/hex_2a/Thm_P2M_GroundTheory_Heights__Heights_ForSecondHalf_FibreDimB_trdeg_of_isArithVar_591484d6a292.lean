-- Prove2me | Theorems.hex_e7.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_trdeg_of_isArithVar_591484d6a292
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_trdeg_of_isArithVar_591484d6a292
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:25:51.973666+00:00
-- url     : https://prove2.me/theorems/e72a5ea1-f061-59e8-884f-190b477f9ecf
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Fibre Dim B trdeg of is Arith Var 591484d6a292: P2 M Ground Theory Heights  Heights For Second Half Fibre Dim B trdeg of is Arith Var 591484d6a292
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Fibre Dim B trdeg of is Arith Var 591484d6a292 construction uses the P2 M Ground Theory Heights  Heights For Second Half Fibre Dim B trdeg of is Arith Var 591484d6a292 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/FibreDimB.lean#L48-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/FibreDimB.lean#L48-L63

import Mathlib
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_40.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PFibreMultiHomog
import Definitions.hex_25.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PEvalKerKrullDim
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_ce.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDimB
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.ForSecondHalf.FibreDimB

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_trdeg_of_isArithVar_591484d6a292 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)}
    {n : ℕ} (hP : IsArithVar P n) :
    ∃ t : ℕ, Algebra.trdeg ℤ (MRing ι ⧸ P) = t ∧ t + 1 = n + Fintype.card K := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«FibreDimB».«trdeg_of_isArithVar» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_trdeg_of_isArithVar_591484d6a292
