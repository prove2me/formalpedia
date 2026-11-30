-- Prove2me | Theorems.hex_e5.hex_24.Thm_NRR_FoxNeuwirthOrderComplex_properFace_trans
-- name    : NRR.FoxNeuwirthOrderComplex.properFace_trans
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:24:12.339208+00:00
-- url     : https://prove2.me/theorems/e5240d92-e4ee-57a9-973c-83db0a287678
-- title:
--   Fox Neuwirth Order Complex: proper Face trans
-- statement:
--   Proper faces compose.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L44-L48
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L44-L48

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section

theorem NRR.FoxNeuwirthOrderComplex.properFace_trans
    {a b c : BarredPermutation p}
    (hab : ProperFace a b) (hbc : ProperFace b c) :
    ProperFace a c := by sorry
