-- Prove2me | Theorems.hex_e1.hex_ec.Thm_Scott1980_Neighborhood_ExampleB_sigmaElt_bot
-- name    : Scott1980.Neighborhood.ExampleB.sigmaElt_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:35:11.702189+00:00
-- url     : https://prove2.me/theorems/e1ecfa2b-b1e9-46e1-adde-89d5a0b95c7f
-- title:
--   Example B: sigma Elt bot
-- statement:
--   **`σ⊥` really is `σ` applied to `⊥`.** `sigmaElt σ ⊥ = sigmaBot σ`, justifying the `σ⊥`
--   notation: applying `σ` to the least element produces the finite element `↑(σΣ*)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L219-L231
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L219-L231

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.List.Infix
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.ExampleB.sigmaElt_bot (σ : Str) : sigmaElt σ B.bot = sigmaBot σ := by sorry
