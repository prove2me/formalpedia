-- Prove2me | Theorems.hex_e7.hex_fa.Thm_QuantumChannel_isCompletelyPositive_comp
-- name    : QuantumChannel.isCompletelyPositive_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:39:51.503132+00:00
-- url     : https://prove2.me/theorems/e7faf0bb-b9ec-5622-97fd-014c98bb46d9
-- title:
--   Quantum Channel: is Completely Positive comp
-- statement:
--   The Quantum Channel construction uses the is Completely Positive comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L525-L537
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L525-L537

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.isCompletelyPositive_comp
    {ℋ₃ : Type w} [Qudit ℋ₃]
    (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) (Ψ : (L ℋ₂) →ₗ[ℂ] (L ℋ₃))
    (hΦ : IsCompletelyPositive Φ)
    (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Ψ.comp Φ) := by sorry
