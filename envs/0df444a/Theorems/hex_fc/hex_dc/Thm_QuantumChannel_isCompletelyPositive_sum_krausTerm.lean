-- Prove2me | Theorems.hex_fc.hex_dc.Thm_QuantumChannel_isCompletelyPositive_sum_krausTerm
-- name    : QuantumChannel.isCompletelyPositive_sum_krausTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:36:27.521299+00:00
-- url     : https://prove2.me/theorems/fcdc8a99-590d-54b6-a898-94b3d084423e
-- title:
--   Quantum Channel: is Completely Positive sum kraus Term
-- statement:
--   The Quantum Channel construction uses the is Completely Positive sum kraus Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L248-L275
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L248-L275

import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.isCompletelyPositive_sum_krausTerm
    {σ : Type*} [Fintype σ]
    (V : σ → (ℋ₁ →ₗ[ℂ] ℋ₂)) :
    IsCompletelyPositive (∑ r, krausTerm (V r)) := by sorry
