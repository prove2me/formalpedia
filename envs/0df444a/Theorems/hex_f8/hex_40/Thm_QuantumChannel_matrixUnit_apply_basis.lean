-- Prove2me | Theorems.hex_f8.hex_40.Thm_QuantumChannel_matrixUnit_apply_basis
-- name    : QuantumChannel.matrixUnit_apply_basis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:45:51.732933+00:00
-- url     : https://prove2.me/theorems/f840cbb8-422e-54ac-b937-1e8d611921ed
-- title:
--   Quantum Channel: matrix Unit apply basis
-- statement:
--   The Quantum Channel construction uses the matrix Unit apply basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L132-L139
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L132-L139

import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.matrixUnit_apply_basis
    (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ ℋ₁)
    (i j k : Fin n) :
    outer_product (b j) (b i) (b k) = if j = k then b i else 0 := by sorry
