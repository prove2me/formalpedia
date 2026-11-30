-- Prove2me | Theorems.hex_e2.hex_d6.Thm_Scott1980_Neighborhood_primrec_meetFoldCode
-- name    : Scott1980.Neighborhood.primrec_meetFoldCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:19.816647+00:00
-- url     : https://prove2.me/theorems/e2d66316-dd4c-5f9f-8899-b6d22673ecc5
-- title:
--   Neighborhood: primrec meet Fold Code
-- statement:
--   The Neighborhood construction uses the primrec meet Fold Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L298-L301
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L298-L301

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable (cons : ℕ → ℕ)

theorem Scott1980.Neighborhood.primrec_meetFoldCode (hconsp : Nat.Primrec cons) :
    Nat.Primrec (meetFoldCode P cons) := by sorry
