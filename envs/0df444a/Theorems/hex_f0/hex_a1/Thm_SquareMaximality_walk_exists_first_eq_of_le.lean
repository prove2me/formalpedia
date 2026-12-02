-- Prove2me | Theorems.hex_f0.hex_a1.Thm_SquareMaximality_walk_exists_first_eq_of_le
-- name    : SquareMaximality.walk_exists_first_eq_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:28.174386+00:00
-- url     : https://prove2.me/theorems/f0a1c7c6-65da-5a7b-a3fd-e809748c5e3b
-- title:
--   Square Maximality: walk exists first eq of le
-- statement:
--   The coordinate-swapped discrete intermediate-value theorem.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Degenerate.lean#L46-L69
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Degenerate.lean#L46-L69

import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph

theorem SquareMaximality.walk_exists_first_eq_of_le
    {S : Finset Point} {u v : {p : Point // p ∈ S}}
    (w : (inducedGrid S).Walk u v) (x : ℤ)
    (hu : u.1.1 ≤ x) (hv : x ≤ v.1.1) :
    ∃ z ∈ w.support, z.1.1 = x := by sorry
