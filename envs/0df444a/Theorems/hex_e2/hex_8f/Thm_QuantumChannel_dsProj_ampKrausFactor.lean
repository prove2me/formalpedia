-- Prove2me | Theorems.hex_e2.hex_8f.Thm_QuantumChannel_dsProj_ampKrausFactor
-- name    : QuantumChannel.dsProj_ampKrausFactor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:36:27.665161+00:00
-- url     : https://prove2.me/theorems/e28ffb21-f231-5a08-8ee5-ffd3dd89ed28
-- title:
--   Quantum Channel: ds Proj amp Kraus Factor
-- statement:
--   The Quantum Channel construction uses the ds Proj amp Kraus Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/AmplificationCore.lean#L453-L458
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/AmplificationCore.lean#L453-L458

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

theorem QuantumChannel.dsProj_ampKrausFactor
    (k : ℕ) (V : ℋ₁ →ₗ[ℂ] ℋ₂) (i : Fin k) (x : DS k ℋ₁) :
    dsProj k ℋ₂ i (ampKrausFactor k V x) = V (dsProj k ℋ₁ i x) := by sorry
