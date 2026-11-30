-- Prove2me | Theorems.hex_dd.hex_59.Thm_GlobalTheory_TensorLeibnizRule_lTensor_leibniz
-- name    : GlobalTheory.TensorLeibnizRule.lTensor_leibniz
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:40:09.016473+00:00
-- url     : https://prove2.me/theorems/dd592884-f522-4b58-b04b-168a869b04a2
-- title:
--   Tensor Leibniz Rule: l Tensor leibniz
-- statement:
--   The Tensor Leibniz Rule construction uses the l Tensor leibniz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LTensorLeibniz.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LTensorLeibniz.lean#L7-L26

import Mathlib
import Definitions.hex_e3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LTensorLeibniz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TensorLeibnizRule
open TensorProduct

theorem GlobalTheory.TensorLeibnizRule.lTensor_leibniz {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (d : Derivation ℂ S S) (x y : TensorProduct ℂ R S) :
    (LinearMap.lTensor R (↑d : S →ₗ[ℂ] S) : TensorProduct ℂ R S → TensorProduct ℂ R S) (x * y) =
      x * (LinearMap.lTensor R (↑d : S →ₗ[ℂ] S) : TensorProduct ℂ R S → TensorProduct ℂ R S) y +
      y * (LinearMap.lTensor R (↑d : S →ₗ[ℂ] S) : TensorProduct ℂ R S → TensorProduct ℂ R S) x := by sorry
