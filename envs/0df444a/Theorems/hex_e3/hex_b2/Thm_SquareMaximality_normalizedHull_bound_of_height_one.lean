-- Prove2me | Theorems.hex_e3.hex_b2.Thm_SquareMaximality_normalizedHull_bound_of_height_one
-- name    : SquareMaximality.normalizedHull_bound_of_height_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:10:08.896543+00:00
-- url     : https://prove2.me/theorems/e3b2d4a5-d8e3-5804-ac15-38de5d8e5aad
-- title:
--   Square Maximality: normalized Hull bound of height one
-- statement:
--   The normalized hull inequality is an equality in the one-row case.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Degenerate.lean#L190-L197
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Degenerate.lean#L190-L197

import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph

theorem SquareMaximality.normalizedHull_bound_of_height_one
    (κ : ℝ) {S : Finset Point} {r : ℕ}
    (hHull : IsRectHull S 0 0 r 1)
    (hconn : (inducedGrid S).Connected) :
    Real.log (tau S : ℝ) - Real.log (tauRect r 1 : ℝ)
      ≤ -κ * ((rectangle 0 0 r 1 \ S).card : ℝ) := by sorry
