-- Prove2me | Theorems.hex_f9.hex_1e.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_rankTwoCancellation
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.rankTwoCancellation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:58:21.875832+00:00
-- url     : https://prove2.me/theorems/f91e396f-56db-566f-80f3-3dacb222a639
-- title:
--   Maximal Flag Code: rank Two Cancellation
-- statement:
--   The internal rank-two source sums vanish for the actual simplicial chain.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagEncodingStepTwo.lean#L98-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagEncodingStepTwo.lean#L98-L99

import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_4e.hex_dd.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepTwo
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
open TopFlagSubdivision

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.rankTwoCancellation : TopFlagSubdivision.RankTwoCancellationTheorem := by sorry
