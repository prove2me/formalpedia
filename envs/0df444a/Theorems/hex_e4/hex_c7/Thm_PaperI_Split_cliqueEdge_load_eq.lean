-- Prove2me | Theorems.hex_e4.hex_c7.Thm_PaperI_Split_cliqueEdge_load_eq
-- name    : PaperI.Split.cliqueEdge_load_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:43:16.943084+00:00
-- url     : https://prove2.me/theorems/e4c7131d-e434-56cf-98b6-4d92e56f703e
-- title:
--   Split: clique Edge load eq
-- statement:
--   The Split construction uses the clique Edge load eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L241-L259
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L241-L259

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

theorem PaperI.Split.cliqueEdge_load_eq (e : CliqueEdge G) :
    (∑ T ∈ Finset.univ.filter (fun T => edgeMem G (Sum.inl e) T), w1 G T)
      = min (kappa G e) 1 := by sorry
