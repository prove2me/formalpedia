-- Prove2me | Theorems.hex_f3.hex_80.Thm_PaperI_Split_b1_le_card
-- name    : PaperI.Split.b1_le_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:46:44.556763+00:00
-- url     : https://prove2.me/theorems/f3806a2c-a07d-5f23-be15-9a58619afeab
-- title:
--   Split: b1 le card
-- statement:
--   `b₁ ≤ |ι|`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L353-L355
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L353-L355

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)

theorem PaperI.Split.b1_le_card : G.b1 ≤ Fintype.card G.ι := by sorry
