-- Prove2me | Theorems.hex_fb.hex_d6.Thm_QEC_Coding_PauliSymplectic_matrixElement_eq_phase_mul_inner_of_relative_vector_eq_zero
-- name    : QEC.Coding.PauliSymplectic.matrixElement_eq_phase_mul_inner_of_relative_vector_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:22:31.116136+00:00
-- url     : https://prove2.me/theorems/fbd64c84-348f-4cbf-b781-5b3f453e4045
-- title:
--   Pauli Symplectic: matrix Element eq phase mul inner of relative vector eq zero
-- statement:
--   Phase-only relative Paulis give the scalar branch of the KL matrix element.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L990-L1027
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L990-L1027

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open Classical
open scoped BigOperators
universe u w
open QEC.Coding.PauliSymplectic
variable {ι : Type u} [Fintype ι]
variable [DecidableEq ι]

theorem QEC.Coding.PauliSymplectic.matrixElement_eq_phase_mul_inner_of_relative_vector_eq_zero
    {E F : Binary ι}
    (hx : (binaryMul (binaryDagger E) F).vector.xPart = 0)
    (hz : (binaryMul (binaryDagger E) F).vector.zPart = 0)
    {ψ φ : Semantics.Qubit.QubitRegister ι} :
    inner Complex (toQubitOperator E ψ) (toQubitOperator F φ) =
      binaryPhaseScalar (binaryMul (binaryDagger E) F).phase * inner Complex ψ φ := by sorry
