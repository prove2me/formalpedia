-- Prove2me | Theorems.hex_e3.hex_88.Thm_GlobalTheory_RingHomTensorExtensionality_ringHom_ext_tensor
-- name    : GlobalTheory.RingHomTensorExtensionality.ringHom_ext_tensor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:11:47.55274+00:00
-- url     : https://prove2.me/theorems/e388e68d-087d-493e-890a-15a81fbca44d
-- title:
--   Ring Hom Tensor Extensionality: ring Hom ext tensor
-- statement:
--   The Ring Hom Tensor Extensionality construction uses the ring Hom ext tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomExtTensor.lean#L5-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomExtTensor.lean#L5-L16

import Mathlib
import Definitions.hex_a6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RingHomTensorExtensionality

theorem GlobalTheory.RingHomTensorExtensionality.ringHom_ext_tensor {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] {g h : TensorProduct R A B →+* C}
    (ha : ∀ a : A, g (a ⊗ₜ[R] (1 : B)) = h (a ⊗ₜ[R] (1 : B)))
    (hb : ∀ b : B, g ((1 : A) ⊗ₜ[R] b) = h ((1 : A) ⊗ₜ[R] b)) : g = h := by sorry
