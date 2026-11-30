-- Prove2me | Theorems.hex_ef.hex_89.Thm_NRR_BarredPermutation_orientationSign_sq
-- name    : NRR.BarredPermutation.orientationSign_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:57.440978+00:00
-- url     : https://prove2.me/theorems/ef89b9e7-9953-5688-9ebc-69df2a71e92d
-- title:
--   Barred Permutation: orientation Sign sq
-- statement:
--   The chosen orientation sign is a unit.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Orientation.lean#L42-L48
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Orientation.lean#L42-L48

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.orientationSign_sq (c : BarredPermutation p) :
    c.orientationSign * c.orientationSign = 1 := by sorry
