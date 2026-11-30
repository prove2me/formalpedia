-- Prove2me | Theorems.hex_f1.hex_e9.Thm_Montgomery_nbrIn_blowUp
-- name    : Montgomery.nbrIn_blowUp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:10:00.938075+00:00
-- url     : https://prove2.me/theorems/f1e9ada7-17c9-473e-adfd-9a0f3b17eae9
-- title:
--   Montgomery: nbr In blow Up
-- statement:
--   The Montgomery construction uses the nbr In blow Up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L51-L60
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L51-L60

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

theorem Montgomery.nbrIn_blowUp {x : V} {i j : Fin r} (hj : j ≠ i) :
    nbrIn (blowUp G r) Prod.snd (x, i) j = G.neighborFinset x ×ˢ {j} := by sorry
