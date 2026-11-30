-- Prove2me | Theorems.hex_e6.hex_e7.Thm_Scott1980_Neighborhood_Exercise824_iterElem_pair_eq_pair
-- name    : Scott1980.Neighborhood.Exercise824.iterElem_pair_eq_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:02:56.415189+00:00
-- url     : https://prove2.me/theorems/e6e76d5b-6b59-5596-b7bf-9f5d417108fd
-- title:
--   Exercise824: iter Elem pair eq pair
-- statement:
--   The `n`-th approximant of `⟨s, t⟩` is exactly the pairing of `aOp`'s and `bOp`'s `n`-th
--   approximants (`Product.lean`'s `pair_fst_snd`, transported through the `toFilter`/`toApproxMap`
--   round trip).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L193-L198
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L193-L198

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.iterElem_pair_eq_pair (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E)) (n : ℕ) :
    (paired s t).iterElem n = pair (toFilter (aOp s t n)) (toFilter (bOp s t n)) := by sorry
