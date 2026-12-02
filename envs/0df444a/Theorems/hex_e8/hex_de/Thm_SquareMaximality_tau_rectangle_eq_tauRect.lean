-- Prove2me | Theorems.hex_e8.hex_de.Thm_SquareMaximality_tau_rectangle_eq_tauRect
-- name    : SquareMaximality.tau_rectangle_eq_tauRect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:50.536252+00:00
-- url     : https://prove2.me/theorems/e8dea8d7-ee0a-5b17-bc05-1a7e69d60c9c
-- title:
--   Square Maximality: tau rectangle eq tau Rect
-- statement:
--   The spanning-tree count of a rectangle is independent of its base point.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Infrastructure.lean#L157-L160
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Infrastructure.lean#L157-L160

import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph

theorem SquareMaximality.tau_rectangle_eq_tauRect (a b : ℤ) (r s : ℕ) :
    tau (rectangle a b r s) = tauRect r s := by sorry
