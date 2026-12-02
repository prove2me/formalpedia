-- Prove2me | Theorems.hex_f6.hex_8b.Thm_SquareMaximality_paper_equality_iff_latticeSquare_of_matrixTree
-- name    : SquareMaximality.paper_equality_iff_latticeSquare_of_matrixTree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:25:47.881711+00:00
-- url     : https://prove2.me/theorems/f68bb881-0b11-5d10-bd9d-de172b4ed201
-- title:
--   Square Maximality: paper equality iff lattice Square of matrix Tree
-- statement:
--   Reusable equality theorem parameterized by the Matrix--Tree interface.
--   The public theorem supplies its proved implementation.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Paper.lean#L84-L89
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Paper.lean#L84-L89

import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.paper_equality_iff_latticeSquare_of_matrixTree
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S = tauRect n n ↔ IsLatticeSquare S n := by sorry
