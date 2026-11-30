-- Prove2me | Theorems.hex_fe.hex_f2.Thm_Scott1980_Neighborhood_translateAbs_sandwich
-- name    : Scott1980.Neighborhood.translateAbs_sandwich
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:17:24.769731+00:00
-- url     : https://prove2.me/theorems/fef25644-7e82-4219-ad56-3d0fdb3d781b
-- title:
--   Neighborhood: translate Abs sandwich
-- statement:
--   **"Be sure to show that this result has the right type."** `translateAbs a b body` always
--   satisfies the defining sandwich equation `f = b∘f∘a` of Scott's `D_a → D_b` translation scheme
--   (the "sense defined above" — see `Proposition810b.elementIsoOfProjectionPair`/
--   `arrowComb_elementIso`), **regardless of `body`** — the *only* thing this uses is idempotence of
--   `a` and `b` (true of every retraction, Definition 8.1, in particular every finitary projection,
--   Definition 8.3). Pure associativity + idempotence, mirroring the book's own one-line proof
--   ("`(a×b)∘(a×b) = ... = a×b`," `Proposition 8.10`'s proof) transplanted to the abstraction case.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise826.lean#L126-L130
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise826.lean#L126-L130

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.translateAbs_sandwich {a b body : ApproximableMap E E}
    (ha : IsRetraction a) (hb : IsRetraction b) :
    b.comp ((translateAbs a b body).comp a) = translateAbs a b body := by sorry
