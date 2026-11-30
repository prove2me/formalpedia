-- Prove2me | Theorems.hex_f7.hex_4f.Thm_Montgomery_total_add
-- name    : Montgomery.total_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:24:58.644234+00:00
-- url     : https://prove2.me/theorems/f74f2fa9-6e25-4e4b-991c-74dd76816f71
-- title:
--   Montgomery: total add
-- statement:
--   The Montgomery construction uses the total add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L107-L109
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L107-L109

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

theorem Montgomery.total_add (ψ φ : Finset V → ℝ) :
    total r G (ψ + φ) = total r G ψ + total r G φ := by sorry
