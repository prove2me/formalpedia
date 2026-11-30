-- Prove2me | Theorems.hex_f0.hex_49.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_maximal_last_isTop
-- name    : NRR.FoxNeuwirthOrderComplex.Simplex.maximal_last_isTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:59.985614+00:00
-- url     : https://prove2.me/theorems/f04926bd-c7e0-5659-98a0-32e6d11d55d0
-- title:
--   Simplex: maximal last is Top
-- statement:
--   The final vertex of a maximal strict flag is top-dimensional.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagClassification.lean#L299-L304
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagClassification.lean#L299-L304

import Definitions.hex_66.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepOne
import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.Simplex

theorem NRR.FoxNeuwirthOrderComplex.Simplex.maximal_last_isTop
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) :
    (s (MaximalFlagCode.simplexIndex hp (MaximalFlagCode.lastStage hp))).IsTop := by sorry
