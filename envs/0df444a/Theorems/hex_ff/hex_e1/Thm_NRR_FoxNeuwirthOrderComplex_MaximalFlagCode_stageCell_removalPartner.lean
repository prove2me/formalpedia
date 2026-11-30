-- Prove2me | Theorems.hex_ff.hex_e1.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_stageCell_removalPartner
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.stageCell_removalPartner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:48:28.711646+00:00
-- url     : https://prove2.me/theorems/ffe19647-bc9c-5d74-bd6e-8dccb7a5cff0
-- title:
--   Maximal Flag Code: stage Cell removal Partner
-- statement:
--   The removal partner gives the same cell away from its one changed intermediate stage.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L505-L515
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L505-L515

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

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.stageCell_removalPartner
    (hp : Nat.Prime p) (i : Fin (p - 2)) (z : Code p) (j : Fin p)
    (hj : j.1 ≠ i.1 + 1) :
    stageCell (removalPartner hp i z) j = stageCell z j := by sorry
