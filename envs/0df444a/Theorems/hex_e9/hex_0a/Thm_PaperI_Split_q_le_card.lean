-- Prove2me | Theorems.hex_e9.hex_0a.Thm_PaperI_Split_q_le_card
-- name    : PaperI.Split.q_le_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:46:46.93994+00:00
-- url     : https://prove2.me/theorems/e90ac471-5058-4bd3-9977-d8fb33206c36
-- title:
--   Split: q le card
-- statement:
--   `q ≤ |ι|`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L348-L350
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L348-L350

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

theorem PaperI.Split.q_le_card : G.q ≤ Fintype.card G.ι := by sorry
