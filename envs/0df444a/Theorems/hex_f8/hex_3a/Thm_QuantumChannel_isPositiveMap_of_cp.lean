-- Prove2me | Theorems.hex_f8.hex_3a.Thm_QuantumChannel_isPositiveMap_of_cp
-- name    : QuantumChannel.isPositiveMap_of_cp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:37:42.819012+00:00
-- url     : https://prove2.me/theorems/f83a45b0-d14f-5424-9d0e-bdc2654239c0
-- title:
--   Quantum Channel: is Positive Map of cp
-- statement:
--   The Quantum Channel construction uses the is Positive Map of cp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/AmplificationCore.lean#L321-L326
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/AmplificationCore.lean#L321-L326

import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.isPositiveMap_of_cp
    (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) :
    IsCompletelyPositive Φ → IsPositiveMap Φ := by sorry
