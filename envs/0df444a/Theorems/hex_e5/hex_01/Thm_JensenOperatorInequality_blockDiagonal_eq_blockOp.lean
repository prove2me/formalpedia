-- Prove2me | Theorems.hex_e5.hex_01.Thm_JensenOperatorInequality_blockDiagonal_eq_blockOp
-- name    : JensenOperatorInequality.blockDiagonal_eq_blockOp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:07.665787+00:00
-- url     : https://prove2.me/theorems/e501aa9e-306e-50ad-86aa-97aa861dfd55
-- title:
--   Jensen Operator Inequality: block Diagonal eq block Op
-- statement:
--   The Jensen Operator Inequality construction uses the block Diagonal eq block Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L242-L245
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L242-L245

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
omit [CompleteSpace ℋ] [Nontrivial ℋ]

theorem JensenOperatorInequality.blockDiagonal_eq_blockOp (A B : QuantumState.B ℋ) :
    blockDiagonal (ℋ := ℋ) A B = blockOp (ℋ := ℋ) A 0 0 B := by sorry
