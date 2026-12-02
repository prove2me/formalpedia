-- Prove2me | Theorems.hex_fc.hex_92.Thm_SquareMaximality_Dual_kingSeparated_boundary_interior
-- name    : SquareMaximality.Dual.kingSeparated_boundary_interior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:29:23.803729+00:00
-- url     : https://prove2.me/theorems/fc92b5fb-a88f-5d5f-8faa-6df68d38d73f
-- title:
--   Dual: king Separated boundary interior
-- statement:
--   The Dual construction uses the king Separated boundary interior property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Components.lean#L68-L97
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Components.lean#L68-L97

import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
import Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.kingSeparated_boundary_interior
    (R S : ℕ) (A : Finset Point)
    (i : Fin (Boundary.canonicalInteriorCount R S A))
    (p : Fin (R + 1) × Fin (S + 1)) (hp : p ∈ canonicalBoundaryPrimal R S A)
    (q : Fin (R + 1) × Fin (S + 1)) (hq : q ∈ canonicalInteriorPrimal R S A i) :
    p ≠ q ∧ ¬Boundary.KingAdjacent (finPoint p) (finPoint q) := by sorry
