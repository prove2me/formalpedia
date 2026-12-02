-- Prove2me | Theorems.hex_e7.hex_cb.Thm_QuantumChannel_choiPositive_of_amplificationPositive
-- name    : QuantumChannel.choiPositive_of_amplificationPositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:40:19.596337+00:00
-- url     : https://prove2.me/theorems/e7cbc42e-da71-5385-9bfb-df6b694f1a54
-- title:
--   Quantum Channel: choi Positive of amplification Positive
-- statement:
--   Amplification positivity applied to the vectorized identity's outer product
--   gives positivity of the Choi operator.
--   Source: this paper, arXiv:2607.05492v1, the implication from positivity of the amplification to Choi
--   positivity in §2.B, p.12. The displayed theorem
--   (no separate number).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L90-L95
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L90-L95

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

theorem QuantumChannel.choiPositive_of_amplificationPositive
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    AmplificationPositive Φ → ChoiPositive b Φ := by sorry
