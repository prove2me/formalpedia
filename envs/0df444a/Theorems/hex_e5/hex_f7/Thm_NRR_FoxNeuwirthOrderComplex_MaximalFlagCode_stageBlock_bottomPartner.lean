-- Prove2me | Theorems.hex_e5.hex_f7.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_stageBlock_bottomPartner
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.stageBlock_bottomPartner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:48:11.677147+00:00
-- url     : https://prove2.me/theorems/e5f78058-cd84-585d-977b-4c5989e7ec83
-- title:
--   Maximal Flag Code: stage Block bottom Partner
-- statement:
--   Swapping the two labels around the first removed cut preserves all positive-stage blocks.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L436-L473
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L436-L473

import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.stageBlock_bottomPartner
    (hp : Nat.Prime p) (z : Code p) {j : Fin p} (hj : 0 < j.1) (x : Fin p) :
    stageBlock (bottomPartner hp z) j x = stageBlock z j x := by sorry
