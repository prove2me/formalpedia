-- Prove2me | Theorems.hex_f8.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_Inter_ptsIntegral_neg_9f9016da5105
-- name    : P2M_GroundTheory_Heights__Heights_Inter_ptsIntegral_neg_9f9016da5105
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T08:00:17.415235+00:00
-- url     : https://prove2.me/theorems/f8e24468-4126-4e3c-aab2-55f061ba5bf8
-- title:
--   P2 M Ground Theory Heights  Heights Inter pts Integral neg 9f9016da5105: P2 M Ground Theory Heights  Heights Inter pts Integral neg 9f9016da5105
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter pts Integral neg 9f9016da5105 construction uses the P2 M Ground Theory Heights  Heights Inter pts Integral neg 9f9016da5105 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PDeLeSemiPos.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PDeLeSemiPos.lean#L33-L43

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_5c.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NoCommonComponentCoordinatesPlane
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_93.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_RegLine
import Definitions.hex_5c.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StPtsAddFirst
import Definitions.hex_77.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StPtsRegLimit
import Definitions.hex_c3.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StPtsMonoSemiPos
import Definitions.hex_0e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StRegCurvBound
import Definitions.hex_98.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StHorizNotMem
import Definitions.hex_3d.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDeLeSemiPos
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_ptsIntegral_neg_9f9016da5105 {e : ℕ} (Q : Ideal (MRing ι)) (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ)
    (f : ((Σ k, ι k) → ℂ) → ℝ) : ptsIntegral Q φ (fun z => -f z) = -ptsIntegral Q φ f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«ptsIntegral_neg» := P2M_GroundTheory_Heights__Heights_Inter_ptsIntegral_neg_9f9016da5105
