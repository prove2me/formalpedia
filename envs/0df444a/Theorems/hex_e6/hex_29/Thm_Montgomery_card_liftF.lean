-- Prove2me | Theorems.hex_e6.hex_29.Thm_Montgomery_card_liftF
-- name    : Montgomery.card_liftF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:06:24.571643+00:00
-- url     : https://prove2.me/theorems/e6299b73-86c1-45e4-953f-5ad40190c337
-- title:
--   Montgomery: card lift F
-- statement:
--   The Montgomery construction uses the card lift F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L86-L86
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L86-L86

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
variable (U : Finset V)
variable {U}

theorem Montgomery.card_liftF (T : Finset {x // x ∈ U}) : #(liftF U T) = #T := by sorry
