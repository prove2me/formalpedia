-- Prove2me | Theorems.hex_e6.hex_c2.Thm_Montgomery_blowUp_divisible
-- name    : Montgomery.blowUp_divisible
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:09:46.248986+00:00
-- url     : https://prove2.me/theorems/e6c2f16e-744d-56e3-8059-f0f1886da7b1
-- title:
--   Montgomery: blow Up divisible
-- statement:
--   The Montgomery construction uses the blow Up divisible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L67-L69
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L67-L69

module
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Montgomery.blowUp_divisible : Divisible (blowUp G r) Prod.snd := by sorry
