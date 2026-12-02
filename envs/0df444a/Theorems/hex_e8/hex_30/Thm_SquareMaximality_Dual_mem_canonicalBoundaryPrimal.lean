-- Prove2me | Theorems.hex_e8.hex_30.Thm_SquareMaximality_Dual_mem_canonicalBoundaryPrimal
-- name    : SquareMaximality.Dual.mem_canonicalBoundaryPrimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:29:08.251105+00:00
-- url     : https://prove2.me/theorems/e83073f1-979c-58c7-a4df-de42ff78fa40
-- title:
--   Dual: mem canonical Boundary Primal
-- statement:
--   The Dual construction uses the mem canonical Boundary Primal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Components.lean#L51-L56
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Components.lean#L51-L56

import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
import Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.mem_canonicalBoundaryPrimal
    {R S : ℕ} {A : Finset Point} {p : Fin (R + 1) × Fin (S + 1)} :
    p ∈ canonicalBoundaryPrimal R S A ↔
      finPoint p ∈
        Boundary.boundaryVacancies R S (Boundary.canonicalVacancies R S A) := by sorry
