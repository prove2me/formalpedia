-- Prove2me | Theorems.hex_fa.hex_1b.Thm_QEC_Coding_BDL26PairedDecoderChannel_heisenberg_logical_mul
-- name    : QEC.Coding.BDL26PairedDecoderChannel.heisenberg_logical_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T19:41:50.271277+00:00
-- url     : https://prove2.me/theorems/fa1b16a0-0bf6-4f85-829f-bb27e58c710d
-- title:
--   BDL26 Paired Decoder Channel: heisenberg logical mul
-- statement:
--   The BDL26 Paired Decoder Channel construction uses the heisenberg logical mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/PairedDecoderChannel.lean#L562-L567
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/PairedDecoderChannel.lean#L562-L567

import Definitions.hex_08.hex_30.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderPhase
import Definitions.hex_56.hex_28.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_BareLogicalPair
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_77.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderChannel
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PairedDecoderChannel
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26PairedDecoderPhase
open StabilizerCode.DecoderDressedLogical
open scoped BigOperators TensorProduct
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26PairedDecoderChannel._p2m_local_instance_c895a38b5b_28
attribute [local instance] QEC.Coding.BDL26PairedDecoderChannel._p2m_local_instance_c895a38b5b_29

theorem QEC.Coding.BDL26PairedDecoderChannel.heisenberg_logical_mul (A B : Operator Qubit.QubitSpace) :
    heisenberg S n (pairEmbedding (barePauliPair S n) A * pairEmbedding (barePauliPair S n) B) =
      heisenberg S n (pairEmbedding (barePauliPair S n) A) *
        heisenberg S n (pairEmbedding (barePauliPair S n) B) := by sorry
