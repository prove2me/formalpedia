-- Prove2me | Theorems.hex_e7.hex_2a.Thm_SquareMaximality_Dual_disjoint_vacancyDualEdges_of_kingSeparated
-- name    : SquareMaximality.Dual.disjoint_vacancyDualEdges_of_kingSeparated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:24:20.946919+00:00
-- url     : https://prove2.me/theorems/e72a667e-7081-5ffb-bea7-c09eb44d3637
-- title:
--   Dual: disjoint vacancy Dual Edges of king Separated
-- statement:
--   King-separated primal sets generate disjoint dual label sets.  This is the
--   edge-disjointness fact used for distinct vacancy components.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean#L154-L166
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean#L154-L166

import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.disjoint_vacancyDualEdges_of_kingSeparated
    {r s : ℕ} {X Y : Finset (Fin r × Fin s)}
    (hsep : ∀ p ∈ X, ∀ q ∈ Y,
      p ≠ q ∧ ¬Boundary.KingAdjacent (finPoint p) (finPoint q)) :
    Disjoint (vacancyDualEdges X) (vacancyDualEdges Y) := by sorry
