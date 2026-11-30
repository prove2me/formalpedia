-- Prove2me | Theorems.hex_f8.hex_6c.Thm_NRR_FoxNeuwirth_cellularBoundary_apply
-- name    : NRR.FoxNeuwirth.cellularBoundary_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:43.183604+00:00
-- url     : https://prove2.me/theorems/f86cb479-201e-5cb1-872c-bfbc73a8f1ec
-- title:
--   Fox Neuwirth: cellular Boundary apply
-- statement:
--   The Fox Neuwirth construction uses the cellular Boundary apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L129-L132
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L129-L132

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section

theorem NRR.FoxNeuwirth.cellularBoundary_apply
    (a b : BarredPermutation p) :
    cellularBoundary b a = signedIncidence a b := by sorry

attribute [defeq] NRR.FoxNeuwirth.cellularBoundary_apply
