-- Prove2me | Theorems.hex_df.hex_ff.Thm_Scott1980_Neighborhood_fixStp_eq
-- name    : Scott1980.Neighborhood.fixStp_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:16.374235+00:00
-- url     : https://prove2.me/theorems/dfffd775-bc30-49cd-a6c6-8c21431fc141
-- title:
--   Neighborhood: fix Stp eq
-- statement:
--   The Neighborhood construction uses the fix Stp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L219-L222
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L219-L222

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
variable (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.fixStp_eq (fincl : ℕ → ℕ) (c acc x : ℕ) :
    fixStp fincl (Nat.pair x (Nat.pair acc c)) = fixPStep fincl c acc x := by sorry
