-- Prove2me | Theorems.hex_ef.hex_8f.Thm_SquareMaximality_Dual_rectanglePrimal_toSimpleGraph
-- name    : SquareMaximality.Dual.rectanglePrimal_toSimpleGraph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:19:48.389804+00:00
-- url     : https://prove2.me/theorems/ef8f0b57-95e9-56bf-b316-bc9007d9a56b
-- title:
--   Dual: rectangle Primal to Simple Graph
-- statement:
--   Forgetting edge labels recovers the usual box product of two paths.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L102-L190
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L102-L190

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.rectanglePrimal_toSimpleGraph (r s : ℕ) :
    (rectanglePrimal r s).toSimpleGraph =
      SimpleGraph.pathGraph r □ SimpleGraph.pathGraph s := by sorry
