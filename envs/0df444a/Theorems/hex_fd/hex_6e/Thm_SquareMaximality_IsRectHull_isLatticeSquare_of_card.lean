-- Prove2me | Theorems.hex_fd.hex_6e.Thm_SquareMaximality_IsRectHull_isLatticeSquare_of_card
-- name    : SquareMaximality.IsRectHull.isLatticeSquare_of_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:49.860851+00:00
-- url     : https://prove2.me/theorems/fd6ec8b5-46e2-5c26-8f8f-505fb90674f2
-- title:
--   Is Rect Hull: is Lattice Square of card
-- statement:
--   A set filling as many points as its rectangular hull has must equal the
--   hull.  In the square case this identifies it as a lattice square.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Geometry.lean#L60-L67
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Geometry.lean#L60-L67

import Mathlib
import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.IsRectHull.isLatticeSquare_of_card
    {S : Finset Point} {a b : ℤ} {n : ℕ}
    (hHull : IsRectHull S a b n n)
    (hcard : S.card = n ^ 2) :
    IsLatticeSquare S n := by sorry
