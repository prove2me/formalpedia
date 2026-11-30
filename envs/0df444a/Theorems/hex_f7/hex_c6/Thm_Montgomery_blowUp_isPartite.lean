-- Prove2me | Theorems.hex_f7.hex_c6.Thm_Montgomery_blowUp_isPartite
-- name    : Montgomery.blowUp_isPartite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:08:53.712441+00:00
-- url     : https://prove2.me/theorems/f7c6c989-4380-518c-bc6e-38028b825c99
-- title:
--   Montgomery: blow Up is Partite
-- statement:
--   The Montgomery construction uses the blow Up is Partite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L43-L43
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L43-L43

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

theorem Montgomery.blowUp_isPartite : IsPartite (blowUp G r) Prod.snd := by sorry
