-- Prove2me | Theorems.hex_e6.hex_eb.Thm_Scott1980_Neighborhood_Example24_out_append_false
-- name    : Scott1980.Neighborhood.Example24.out_append_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:15:21.926171+00:00
-- url     : https://prove2.me/theorems/e6ebfdcd-211e-5860-a76a-e852f7a987f6
-- title:
--   Example24: out append false
-- statement:
--   **A leading `0` always emits it and continues copying.** `out([0]++τ) = 0::out τ`, for every
--   tail `τ`. (Exercise 2.17's first equation, at the token level.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L96-L96
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L96-L96

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example24.out_append_false (τ : Str) : out ([false] ++ τ) = false :: out τ := by sorry
