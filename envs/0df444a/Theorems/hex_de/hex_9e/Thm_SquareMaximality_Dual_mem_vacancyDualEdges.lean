-- Prove2me | Theorems.hex_de.hex_9e.Thm_SquareMaximality_Dual_mem_vacancyDualEdges
-- name    : SquareMaximality.Dual.mem_vacancyDualEdges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:22:12.55496+00:00
-- url     : https://prove2.me/theorems/de9eb50d-9755-530d-bcec-9b412821a91d
-- title:
--   Dual: mem vacancy Dual Edges
-- statement:
--   The Dual construction uses the mem vacancy Dual Edges property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean#L119-L123
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean#L119-L123

import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.mem_vacancyDualEdges
    {r s : ℕ} {X : Finset (Fin r × Fin s)} {e : RectangleEdge r s} :
    e ∈ vacancyDualEdges X ↔ ∃ p ∈ X, PrimalIncident p e := by sorry
