-- Prove2me | Theorems.hex_e0.hex_f3.Thm_SquareMaximality_paper_equality_iff_latticeSquare_of_penalties
-- name    : SquareMaximality.paper_equality_iff_latticeSquare_of_penalties
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:15.897837+00:00
-- url     : https://prove2.me/theorems/e0f3dad7-1c24-5ab3-b683-ab3f96126d09
-- title:
--   Square Maximality: paper equality iff lattice Square of penalties
-- statement:
--   The manuscript's equality characterization, conditional on its named inputs.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Main.lean#L99-L103
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Main.lean#L99-L103

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.paper_equality_iff_latticeSquare_of_penalties
    (inputs : EqualityInputs squareLatticeEntropy)
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S = tauRect n n ↔ IsLatticeSquare S n := by sorry
