-- Prove2me | Theorems.hex_dd.hex_38.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_aeval_eq_eval_map_d4b4a6be3242
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_aeval_eq_eval_map_d4b4a6be3242
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:26:49.556852+00:00
-- url     : https://prove2.me/theorems/dd38dafc-247e-5664-b75b-a0bd99dfb1b7
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos aeval eq eval map d4b4a6be3242: P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos aeval eq eval map d4b4a6be3242
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos aeval eq eval map d4b4a6be3242 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos aeval eq eval map d4b4a6be3242 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorPos.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorPos.lean#L17-L19

import Mathlib
import Definitions.hex_1d.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorPos
import Definitions.hex_16.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenFibreHomog
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorPos
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_aeval_eq_eval_map_d4b4a6be3242 (z : (Σ k, ι k) → ℂ) (F : MRing ι) :
    aeval z F = eval z (map (Int.castRingHom ℂ) F) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VertFactorPos».«aeval_eq_eval_map» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_aeval_eq_eval_map_d4b4a6be3242
