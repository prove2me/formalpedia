-- Prove2me | Theorems.hex_ef.hex_c2.Thm_Montgomery_nbrIn_subset
-- name    : Montgomery.nbrIn_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:31:39.408215+00:00
-- url     : https://prove2.me/theorems/efc2b856-60c1-4140-93e1-343c715e5b9b
-- title:
--   Montgomery: nbr In subset
-- statement:
--   The Montgomery construction uses the nbr In subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L52-L55
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L52-L55

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.nbrIn_subset (v : V) (i : Fin r) : nbrIn G part v i ⊆ P part i := by sorry
