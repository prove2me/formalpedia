-- Prove2me | Theorems.hex_dd.hex_d4.Thm_Scott1980_Neighborhood_DAtom_recDecidable
-- name    : Scott1980.Neighborhood.DAtom_recDecidable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:01:17.5612+00:00
-- url     : https://prove2.me/theorems/ddd45ec5-fda4-41b5-8c6c-3e386399ee8a
-- title:
--   Neighborhood: DAtom rec Decidable
-- statement:
--   **Part 5's headline result.** `D`-side atom emptiness (in the `idxSet` sense above) is
--   recursively decidable in the two constraint-list codes, for any `ComputablePresentation` of `D`.
--   The primitive-recursive deciders `cons`/`incl` are extracted from `P.cons_computable`/
--   `P.incl_computable` *inside* this `Prop`-valued goal — an ordinary `Exists`-elimination into a
--   `Prop`, so this needs no `Classical.choice` beyond what `P` itself already carries.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L366-L380
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L366-L380

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable (cons : ℕ → ℕ)
variable (incl : ℕ → ℕ)

theorem Scott1980.Neighborhood.DAtom_recDecidable :
    RecDecidable₂ (fun posC negC => DAtom P (decodeList posC) (decodeList negC) = ∅) := by sorry
