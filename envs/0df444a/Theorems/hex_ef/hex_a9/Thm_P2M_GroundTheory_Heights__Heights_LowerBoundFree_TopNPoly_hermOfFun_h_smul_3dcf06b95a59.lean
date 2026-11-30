-- Prove2me | Theorems.hex_ef.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_hermOfFun_h_smul_3dcf06b95a59
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_hermOfFun_h_smul_3dcf06b95a59
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:34:31.129109+00:00
-- url     : https://prove2.me/theorems/efa95d00-77c2-52f3-a033-025dbb61baab
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Top NPoly herm Of Fun h smul 3dcf06b95a59: P2 M Ground Theory Heights  Heights Lower Bound Free Top NPoly herm Of Fun h smul 3dcf06b95a59
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Top NPoly herm Of Fun h smul 3dcf06b95a59 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Top NPoly herm Of Fun h smul 3dcf06b95a59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTopNPoly.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTopNPoly.lean#L41-L47

import Mathlib
import Definitions.hex_70.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTopNPoly
import Definitions.hex_1d.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorPos
import Definitions.hex_2d.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegSmooth
import Definitions.hex_3d.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChangeOfModel
import Definitions.hex_75.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZCombExpand
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.TopNPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_hermOfFun_h_smul_3dcf06b95a59 {a : K → ℤ} {F : ((Σ k, ι k) → ℂ) → ℝ} {z : (Σ k, ι k) → ℂ} {c : K → ℂ}
    (hc : ∀ k, c k ≠ 0) (hzc : z = torusSmul c (orbitRep z)) (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0)
    (hF : 0 < F (orbitRep z)) :
    (hermOfFun ι a F).h z = (∏ k, ‖c k‖ ^ a k) * F (orbitRep z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«TopNPoly».«hermOfFun_h_smul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_hermOfFun_h_smul_3dcf06b95a59
