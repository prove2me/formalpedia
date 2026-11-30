-- Prove2me | Theorems.hex_e1.hex_5b.Thm_QEC_Coding_PauliSymplectic_cssXCheck_toQubitOperator_commute_cssZCheck_of_symplecticForm_eq_zero
-- name    : QEC.Coding.PauliSymplectic.cssXCheck_toQubitOperator_commute_cssZCheck_of_symplecticForm_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:20:30.862751+00:00
-- url     : https://prove2.me/theorems/e15b877a-f989-4b82-8413-4258b6dc9e0e
-- title:
--   Pauli Symplectic: css XCheck to Qubit Operator commute css ZCheck of symplectic Form eq zero
-- statement:
--   Binary CSS X/Z checks commute as concrete qubit-register operators when their
--   CSS-shaped symplectic form vanishes.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L1179-L1187
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L1179-L1187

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

theorem QEC.Coding.PauliSymplectic.cssXCheck_toQubitOperator_commute_cssZCheck_of_symplecticForm_eq_zero
    {x z : Word (ZMod 2) ι}
    (h :
      symplecticForm ({ xPart := x, zPart := 0 } : SymplecticVector (ZMod 2) ι)
        ({ xPart := 0, zPart := z } : SymplecticVector (ZMod 2) ι) = 0) :
    toQubitOperator (cssXCheck x) * toQubitOperator (cssZCheck z) =
      toQubitOperator (cssZCheck z) * toQubitOperator (cssXCheck x) := by sorry
