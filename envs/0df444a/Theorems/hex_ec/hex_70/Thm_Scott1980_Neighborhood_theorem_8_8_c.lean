-- Prove2me | Theorems.hex_ec.hex_70.Thm_Scott1980_Neighborhood_theorem_8_8_c
-- name    : Scott1980.Neighborhood.theorem_8_8_c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:15:06.580477+00:00
-- url     : https://prove2.me/theorems/ec70fc7d-0a04-4a15-a1ae-71b0f503d298
-- title:
--   Neighborhood: theorem 8 8 c
-- statement:
--   **Theorem 8.8(c) (Scott 1981, PRG-19), headline.** If `a : U → U` is a computable, finitary
--   projection of the universal domain, then `{Y ∈ U ∣ Y a Y}` is effectively given (and, unconditionally
--   by Theorem 8.5, a subsystem of `U`). As in Theorem 8.6(c)'s converse, `hfin` is carried in the
--   signature to match Scott's stated hypothesis on `a`, but is **not** actually needed by this
--   implication — only `hcomp` drives the effectiveness argument; this is called out here rather than
--   silently dropping the hypothesis.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88m.lean#L101-L104
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88m.lean#L101-L104

import Definitions.hex_24.hex_64.Def_Scott1980_Neighborhood_Theorem88l
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_74.hex_44.Def_Scott1980_Neighborhood_Theorem88m
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.theorem_8_8_c {a : ApproximableMap U U} (_hfin : IsFinitaryProjection a)
    (hcomp : IsComputableMap UComputablePresentation UComputablePresentation a) :
    (fixedNbhd a).IsEffectivelyGiven ∧ fixedNbhd a ◁ U := by sorry
