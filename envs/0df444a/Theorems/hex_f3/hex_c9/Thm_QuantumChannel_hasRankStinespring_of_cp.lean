-- Prove2me | Theorems.hex_f3.hex_c9.Thm_QuantumChannel_hasRankStinespring_of_cp
-- name    : QuantumChannel.hasRankStinespring_of_cp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:43:09.468307+00:00
-- url     : https://prove2.me/theorems/f3c96d9f-23bb-5e7b-9486-5eb32b3fd936
-- title:
--   Quantum Channel: has Rank Stinespring of cp
-- statement:
--   The Quantum Channel construction uses the has Rank Stinespring of cp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L352-L356
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L352-L356

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.hasRankStinespring_of_cp
    (b : Module.Basis ι ℂ ℋ₁) (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) :
    IsCompletelyPositive Φ → HasRankStinespring b Φ := by sorry
