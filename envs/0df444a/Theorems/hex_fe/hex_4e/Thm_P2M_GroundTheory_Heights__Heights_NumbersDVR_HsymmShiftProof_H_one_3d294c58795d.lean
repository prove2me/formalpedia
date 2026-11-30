-- Prove2me | Theorems.hex_fe.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_H_one_3d294c58795d
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_H_one_3d294c58795d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:41:27.512999+00:00
-- url     : https://prove2.me/theorems/fe4ed53a-a833-50ab-99b7-e81e1f6c2301
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof H one 3d294c58795d: P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof H one 3d294c58795d
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof H one 3d294c58795d construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Hsymm Shift Proof H one 3d294c58795d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PHsymmShift.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PHsymmShift.lean#L84-L88

import Mathlib
import Definitions.hex_fd.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsHsymmShift
import Definitions.hex_82.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PNumericalSegre
import Definitions.hex_4c.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_RingKrullDimQuotComapRename
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_b0.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHsymmShift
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
open GroundTheory.Heights₂.Heights.NumbersDVR.HsymmShiftProof
open NumericalSegreProof
variable {F : Type u} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_H_one_3d294c58795d (W : Ideal (MRing ι F)) (x : Fin 1 → K → ℤ) (c : ℕ) (L : List (K → ℤ)) :
    H W x c L = intNumL F W (List.replicate c (x 0) ++ L) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«HsymmShiftProof».«H_one» := P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_H_one_3d294c58795d
