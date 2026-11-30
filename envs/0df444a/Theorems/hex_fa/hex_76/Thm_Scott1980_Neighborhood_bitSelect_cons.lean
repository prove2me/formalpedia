-- Prove2me | Theorems.hex_fa.hex_76.Thm_Scott1980_Neighborhood_bitSelect_cons
-- name    : Scott1980.Neighborhood.bitSelect_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:26.73386+00:00
-- url     : https://prove2.me/theorems/fa76efe9-8d79-56dc-8771-4a90a8b6149b
-- title:
--   Neighborhood: bit Select cons
-- statement:
--   The Neighborhood construction uses the bit Select cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L325-L327
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L325-L327

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)

theorem Scott1980.Neighborhood.bitSelect_cons (e : ℕ) (L : List ℕ) (b : ℕ) :
    bitSelect (e :: L) b =
      if b % 2 = 1 then e :: bitSelect L (b / 2) else bitSelect L (b / 2) := by sorry
