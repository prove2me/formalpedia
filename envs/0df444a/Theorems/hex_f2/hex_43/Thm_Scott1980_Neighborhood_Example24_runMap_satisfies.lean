-- Prove2me | Theorems.hex_f2.hex_43.Thm_Scott1980_Neighborhood_Example24_runMap_satisfies
-- name    : Scott1980.Neighborhood.Example24.runMap_satisfies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:08:18.781136+00:00
-- url     : https://prove2.me/theorems/f2430856-483d-52d1-b8fc-6fcaffcf3222
-- title:
--   Example24: run Map satisfies
-- statement:
--   **`runMap` satisfies its own defining equations.** `zero`/`oneOne`/`oneZero` are direct
--   instances of the two "shift formulas" (`runMap_toElementMap_sigmaElt` on the input side,
--   `sigmaElt_runMap_toElementMap` on the output side), using that the output of a leading `0`
--   (resp. `11`, `10`) is fixed by `out_append_false`/`out_append_trueTrue`/`out_append_trueFalse`
--   regardless of the tail. `one` reads off the unique cone (`Λ`) that `⊥` sits in
--   (`bot_mem_cone_iff`), where `out [true] = []`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L216-L260
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L216-L260

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example24.runMap_satisfies : SatisfiesRunEquations runMap := by sorry
