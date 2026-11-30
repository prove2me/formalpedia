-- Prove2me | Theorems.hex_e5.hex_83.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_mul_left_e36babbe62bc
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_mul_left_e36babbe62bc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:13:04.887326+00:00
-- url     : https://prove2.me/theorems/e5830a03-858d-5774-8738-c72185e64b53
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval mul left e36babbe62bc: P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval mul left e36babbe62bc
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval mul left e36babbe62bc construction uses the P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval mul left e36babbe62bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean#L23-L27

import Mathlib
import Definitions.hex_54.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberExpansionIndependence
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
variable {K : Type*} {ι : K → Type*} {R : Type*} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_mul_left_e36babbe62bc (c : ℤ) (n Z : Ideal (MRing ι R) → ℤ) (hZ : (Function.support Z).Finite) :
    cycEval (fun W => c * n W) Z = c * cycEval n Z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«cycEval_mul_left» := P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_mul_left_e36babbe62bc
