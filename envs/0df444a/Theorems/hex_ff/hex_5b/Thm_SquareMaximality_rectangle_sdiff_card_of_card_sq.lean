-- Prove2me | Theorems.hex_ff.hex_5b.Thm_SquareMaximality_rectangle_sdiff_card_of_card_sq
-- name    : SquareMaximality.rectangle_sdiff_card_of_card_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:50.52951+00:00
-- url     : https://prove2.me/theorems/ff5bf1f7-3df2-5f6b-b599-9b69b5a1edf4
-- title:
--   Square Maximality: rectangle sdiff card of card sq
-- statement:
--   Missing-point count when the contained set has square cardinality.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Geometry.lean#L32-L37
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Geometry.lean#L32-L37

import Mathlib
import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.rectangle_sdiff_card_of_card_sq
    {S : Finset Point} {a b : ℤ} {r s n : ℕ}
    (hS : S ⊆ rectangle a b r s)
    (hcard : S.card = n ^ 2) :
    (rectangle a b r s \ S).card = r * s - n ^ 2 := by sorry
