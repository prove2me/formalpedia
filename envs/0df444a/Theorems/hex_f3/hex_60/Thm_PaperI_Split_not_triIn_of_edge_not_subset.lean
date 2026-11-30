-- Prove2me | Theorems.hex_f3.hex_60.Thm_PaperI_Split_not_triIn_of_edge_not_subset
-- name    : PaperI.Split.not_triIn_of_edge_not_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:47:13.932385+00:00
-- url     : https://prove2.me/theorems/f360d1bb-f581-52d2-9c45-5451520be9aa
-- title:
--   Split: not tri In of edge not subset
-- statement:
--   The Split construction uses the not tri In of edge not subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L567-L571
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L567-L571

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

theorem PaperI.Split.not_triIn_of_edge_not_subset (S : Finset (Fin G.p)) (e : CliqueEdge G)
    (he : ¬ (e.val.1 ∈ S ∧ e.val.2 ∈ S)) (t : CliqueTri G)
    (ht : edgeMem G (Sum.inl e) (Sum.inl t)) :
    ¬ (t.val.1 ∈ S ∧ t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S) := by sorry
