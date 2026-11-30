-- Prove2me | Theorems.hex_e7.hex_a1.Thm_PaperI_Split_edgeCount_eq
-- name    : PaperI.Split.edgeCount_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:43:24.094631+00:00
-- url     : https://prove2.me/theorems/e7a1a27f-5e74-4afa-b989-d872351699b9
-- title:
--   Split: edge Count eq
-- statement:
--   **(L1) Edge count.** `|E| = C(p,2) + b≥2 + b₁`  (paper (2.1)).
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L367-L372
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L367-L372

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

theorem PaperI.Split.edgeCount_eq :
    (G.edgeCount : ℝ) = (Nat.choose G.p 2 : ℝ) + (G.bge2 : ℝ) + (G.b1 : ℝ) := by sorry
