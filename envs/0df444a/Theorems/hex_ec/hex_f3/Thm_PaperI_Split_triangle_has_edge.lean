-- Prove2me | Theorems.hex_ec.hex_f3.Thm_PaperI_Split_triangle_has_edge
-- name    : PaperI.Split.triangle_has_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:44:38.447088+00:00
-- url     : https://prove2.me/theorems/ecf3a94d-788c-4257-b5e1-e84e93c21cb6
-- title:
--   Split: triangle has edge
-- statement:
--   Every triangle contains at least one edge (namely its clique edge).
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L76-L79
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L76-L79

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

theorem PaperI.Split.triangle_has_edge (T : Triangle G) : ∃ e : Edge G, edgeMem G e T := by sorry
