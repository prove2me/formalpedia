-- Prove2me | Theorems.hex_e3.hex_dc.Thm_Scott1980_Neighborhood_Exercise516_prod_principal_pair
-- name    : Scott1980.Neighborhood.Exercise516.prod_principal_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:08:37.408782+00:00
-- url     : https://prove2.me/theorems/e3dc9975-29b0-5ac5-8fe7-acc962b3ebc3
-- title:
--   Exercise516: prod principal pair
-- statement:
--   The Exercise516 construction uses the prod principal pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L449-L461
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L449-L461

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise516.prod_principal_pair (b₀ : Bool) (σ : Str) (b₁ : Bool) (τ : Str) :
    (prod C C).principal (prod_mem_prodNbhd (memC_shape b₀ σ) (memC_shape b₁ τ))
      = pair (shapeElem b₀ σ) (shapeElem b₁ τ) := by sorry
