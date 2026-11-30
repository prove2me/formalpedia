-- Prove2me | Theorems.hex_ea.hex_50.Thm_PvsNP_matrix_rank_add_error_card_ge
-- name    : PvsNP.matrix_rank_add_error_card_ge
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T19:55:33.085804+00:00
-- url     : https://prove2.me/theorems/ea505f5f-cb0a-40fd-8da3-f48e7b221c1f
-- title:
--   Entry changes can only remove one unit of full row rank per error
-- statement:
--   A finite matrix over a field has independent rows. If a second matrix of the same shape differs only on a finite set of specified entries, its rank is at least the original row count minus the number of those entries.
-- source:
--   Sparse error stability of full-rank communication minors of graph-CNF probe functions.

import Mathlib

theorem PvsNP.matrix_rank_add_error_card_ge {F I J : Type*} [Field F] [Fintype I] [Fintype J]
    (base other : Matrix I J F) (errors : Finset (I × J))
    (independent : LinearIndependent F base.row)
    (covered : ∀ i j, base i j ≠ other i j → (i, j) ∈ errors) :
    Fintype.card I ≤ other.rank + errors.card := by sorry
