-- Prove2me | Theorems.hex_e9.hex_a9.Thm_QuantumChannel_hasRankStinespring_of_hasRankKraus
-- name    : QuantumChannel.hasRankStinespring_of_hasRankKraus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:40:33.887316+00:00
-- url     : https://prove2.me/theorems/e9a9b585-a982-5b5e-aa4f-32cc0d17c0ed
-- title:
--   Quantum Channel: has Rank Stinespring of has Rank Kraus
-- statement:
--   Construct the Stinespring representation from the Kraus operators and
--   identify the environment dimension with the cardinality of their index type.
--   Source: this paper, arXiv:2607.05492v1, the implication from a Kraus representation with a rank
--   condition to a Stinespring representation in §2.B, p.12. The displayed theorem
--   (no separate number).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L256-L265
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L256-L265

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

theorem QuantumChannel.hasRankStinespring_of_hasRankKraus
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    HasRankKraus b Φ → HasRankStinespring b Φ := by sorry
