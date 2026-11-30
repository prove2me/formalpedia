-- Prove2me | Theorems.hex_fb.hex_f7.Thm_Montgomery_load_comm
-- name    : Montgomery.load_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:24:54.555728+00:00
-- url     : https://prove2.me/theorems/fbf71247-73f4-4bdd-babb-bcb49cb32a88
-- title:
--   Montgomery: load comm
-- statement:
--   The Montgomery construction uses the load comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L82-L84
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L82-L84

module
public import Mathlib
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Montgomery.load_comm (ψ : Finset V → ℝ) (p q : V) :
    load r G ψ p q = load r G ψ q p := by sorry
