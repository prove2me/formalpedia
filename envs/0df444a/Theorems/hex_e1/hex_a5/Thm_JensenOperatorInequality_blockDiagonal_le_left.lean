-- Prove2me | Theorems.hex_e1.hex_a5.Thm_JensenOperatorInequality_blockDiagonal_le_left
-- name    : JensenOperatorInequality.blockDiagonal_le_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:24.932593+00:00
-- url     : https://prove2.me/theorems/e1a56bbe-bcb3-5145-a883-e09e5a6df62f
-- title:
--   Jensen Operator Inequality: block Diagonal le left
-- statement:
--   The Jensen Operator Inequality construction uses the block Diagonal le left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L355-L378
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L355-L378

import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
set_option autoImplicit true
open JensenOperatorInequality
universe u
open LownerHeinzTheorem
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_46
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_47
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_306
omit [Nontrivial ℋ]

theorem JensenOperatorInequality.blockDiagonal_le_left {A0 A1 B0 B1 : QuantumState.B ℋ}
    (h : blockDiagonal (ℋ := ℋ) A0 A1 ≤ blockDiagonal (ℋ := ℋ) B0 B1) :
    A0 ≤ B0 := by sorry
