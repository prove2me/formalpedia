-- Prove2me | Theorems.hex_f6.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_length_quot_span_ringEquiv_2fda0077679f
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_length_quot_span_ringEquiv_2fda0077679f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:25.553798+00:00
-- url     : https://prove2.me/theorems/f6b4b50b-3b7d-5aa3-a978-2e87f1b705cf
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR length quot span ring Equiv 2fda0077679f: P2 M Ground Theory Heights  Heights Numbers DVR length quot span ring Equiv 2fda0077679f
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR length quot span ring Equiv 2fda0077679f construction uses the P2 M Ground Theory Heights  Heights Numbers DVR length quot span ring Equiv 2fda0077679f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpFibreSemilocal.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpFibreSemilocal.lean#L14-L20

import Mathlib
import Definitions.hex_a1.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreSemilocalCut
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_e5.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpFibreSemilocal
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
universe u

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_length_quot_span_ringEquiv_2fda0077679f {R R' : Type*} [CommRing R] [CommRing R'] (ψ : R ≃+* R') (r : R) :
    Module.length R (R ⧸ Ideal.span {r}) = Module.length R' (R' ⧸ Ideal.span {ψ r}) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«length_quot_span_ringEquiv» := P2M_GroundTheory_Heights__Heights_NumbersDVR_length_quot_span_ringEquiv_2fda0077679f
