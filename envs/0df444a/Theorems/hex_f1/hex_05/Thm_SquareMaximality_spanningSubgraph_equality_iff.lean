-- Prove2me | Theorems.hex_f1.hex_05.Thm_SquareMaximality_spanningSubgraph_equality_iff
-- name    : SquareMaximality.spanningSubgraph_equality_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:26:36.267149+00:00
-- url     : https://prove2.me/theorems/f105d9ee-dafe-5838-a9c7-9338b5e04d7e
-- title:
--   Square Maximality: spanning Subgraph equality iff
-- statement:
--   Equality for an arbitrary square-lattice spanning subgraph requires both
--   the full induced edge set and a translated `n × n` square vertex set.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Theorem.lean#L60-L66
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Theorem.lean#L60-L66

import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
import Definitions.hex_bd.hex_cd.Def_SquareMaximality_Theorem
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
universe uV uE

theorem SquareMaximality.spanningSubgraph_equality_iff
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2)
    (G : SimpleGraph {p : Point // p ∈ S}) (hG : G ≤ inducedGrid S) :
    treeCount G = tauRect n n ↔
      G = inducedGrid S ∧ IsLatticeSquare S n := by sorry
