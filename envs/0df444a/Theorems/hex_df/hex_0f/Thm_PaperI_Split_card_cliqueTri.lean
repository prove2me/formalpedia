-- Prove2me | Theorems.hex_df.hex_0f.Thm_PaperI_Split_card_cliqueTri
-- name    : PaperI.Split.card_cliqueTri
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:47:43.581313+00:00
-- url     : https://prove2.me/theorems/df0fc11f-ddff-53a6-81ac-0b91f343f782
-- title:
--   Split: card clique Tri
-- statement:
--   The Split construction uses the card clique Tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L868-L881
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L868-L881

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

theorem PaperI.Split.card_cliqueTri : Fintype.card (CliqueTri G) = Nat.choose G.p 3 := by sorry
