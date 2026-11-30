-- Prove2me | Theorems.hex_f8.hex_ad.Thm_Montgomery_load_smul
-- name    : Montgomery.load_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:24:43.136744+00:00
-- url     : https://prove2.me/theorems/f8ad29cf-2445-4927-9c7c-ab1fd9ab4c4c
-- title:
--   Montgomery: load smul
-- statement:
--   The Montgomery construction uses the load smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L69-L71
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L69-L71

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

theorem Montgomery.load_smul (c : ℝ) (ψ : Finset V → ℝ) (p q : V) :
    load r G (c • ψ) p q = c * load r G ψ p q := by sorry
