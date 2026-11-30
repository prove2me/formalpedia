-- Prove2me | Theorems.hex_ef.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLine_oscRho_smul_e3c7aef60b72
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLine_oscRho_smul_e3c7aef60b72
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:52:55.374231+00:00
-- url     : https://prove2.me/theorems/efe937a3-1a23-463a-9bc9-ffe832b498ec
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line osc Rho smul e3c7aef60b72: P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line osc Rho smul e3c7aef60b72
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line osc Rho smul e3c7aef60b72 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line osc Rho smul e3c7aef60b72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/OscMuLineObjects.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/OscMuLineObjects.lean#L24-L28

import Mathlib
import Definitions.hex_b9.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_OscWeight
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_a6.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_OscMuLineObjects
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
open ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.OscLine

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLine_oscRho_smul_e3c7aef60b72 (c : Unit → ℂ) (hc : ∀ k, c k ≠ 0) (z : (Σ _ : Unit, Fin 2) → ℂ) :
    oscRho (torusSmul c z) = oscRho z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«OscLine».«oscRho_smul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLine_oscRho_smul_e3c7aef60b72
