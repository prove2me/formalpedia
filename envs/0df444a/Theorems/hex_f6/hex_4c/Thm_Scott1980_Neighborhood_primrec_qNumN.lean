-- Prove2me | Theorems.hex_f6.hex_4c.Thm_Scott1980_Neighborhood_primrec_qNumN
-- name    : Scott1980.Neighborhood.primrec_qNumN
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:08:08.09166+00:00
-- url     : https://prove2.me/theorems/f64cfe5c-a926-5a56-8053-3d385ee307b0
-- title:
--   Neighborhood: primrec q Num N
-- statement:
--   The Neighborhood construction uses the primrec q Num N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L116-L116
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L116-L116

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_qNumN : Nat.Primrec qNumN := by sorry
