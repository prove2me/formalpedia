-- Prove2me | Theorems.hex_f8.hex_57.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_everyMaximalFlagEncoded
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.everyMaximalFlagEncoded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:55:05.279148+00:00
-- url     : https://prove2.me/theorems/f85743f8-6c5c-540f-b67c-14f3c6053945
-- title:
--   Maximal Flag Code: every Maximal Flag Encoded
-- statement:
--   Every maximal strict flag is encoded by the explicit stage construction.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagClassification.lean#L578-L581
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagClassification.lean#L578-L581

import Definitions.hex_66.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepOne
import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.everyMaximalFlagEncoded (hp : Nat.Prime p) :
    EveryMaximalFlagEncoded hp := by sorry
