-- Prove2me | Theorems.hex_fe.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FA_eq_prod_e63b2ef9c8d1
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FA_eq_prod_e63b2ef9c8d1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:49:55.334106+00:00
-- url     : https://prove2.me/theorems/fee2b3ee-8a1b-58b4-a9fe-40e8ac1dc6c9
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free FA eq prod e63b2ef9c8d1: P2 M Ground Theory Heights  Heights Lower Bound Free FA eq prod e63b2ef9c8d1
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free FA eq prod e63b2ef9c8d1 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free FA eq prod e63b2ef9c8d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L185-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean#L185-L190

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_7c.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PfAtZero
import Definitions.hex_2a.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagGrassPush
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FA_eq_prod_e63b2ef9c8d1 (cf : ℚ) : FA Ψ N j cf = C cf * ∏ i, linForm Ψ N (faForms Ψ N j i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FA_eq_prod» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FA_eq_prod_e63b2ef9c8d1
