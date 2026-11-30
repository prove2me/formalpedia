-- Prove2me | Theorems.hex_fa.hex_47.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_toSimplex_apply
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.toSimplex_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:47:39.514784+00:00
-- url     : https://prove2.me/theorems/fa477172-d863-5b1b-ad18-c29269fd7522
-- title:
--   Maximal Flag Code: to Simplex apply
-- statement:
--   The Maximal Flag Code construction uses the to Simplex apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L406-L409
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L406-L409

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

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.toSimplex_apply
    (hp : Nat.Prime p) (z : Code p) (i : Fin (p - 1 + 1)) :
    toSimplex hp z i = stageCell z (stageIndex hp i) := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.toSimplex_apply
