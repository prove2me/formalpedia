-- Prove2me | Theorems.hex_fd.hex_9a.Thm_GlobalTheory_NilpotentFlat_rTensor_lTensor_apply
-- name    : GlobalTheory.NilpotentFlat.rTensor_lTensor_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:45.946805+00:00
-- url     : https://prove2.me/theorems/fd9a52fc-9a9e-5594-9b82-d4639c094fb5
-- title:
--   Nilpotent Flat: r Tensor l Tensor apply
-- statement:
--   The Nilpotent Flat construction uses the r Tensor l Tensor apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RTensorInjectiveOfPowSmulEqBot.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RTensorInjectiveOfPowSmulEqBot.lean#L7-L11

import Mathlib
import Definitions.hex_29.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RTensorInjectiveOfPowSmulEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct LinearMap Function
open GlobalTheory GlobalTheory.NilpotentFlat

theorem GlobalTheory.NilpotentFlat.rTensor_lTensor_apply {R : Type} [CommRing R] {M M' A A' : Type} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup A] [Module R A] [AddCommGroup A']
    [Module R A'] (g : M →ₗ[R] M') (f : A →ₗ[R] A') (x : M ⊗[R] A) :
    rTensor A' g (lTensor M f x) = lTensor M' f (rTensor A g x) := by sorry
