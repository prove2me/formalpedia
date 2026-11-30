-- Prove2me | Theorems.hex_f6.hex_19.Thm_Scott1980_Neighborhood_ApproximableMap_outerOp_apply
-- name    : Scott1980.Neighborhood.ApproximableMap.outerOp_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:27:47.186553+00:00
-- url     : https://prove2.me/theorems/f6191b06-7e36-5942-bcea-fee75df3514a
-- title:
--   Approximable Map: outer Op apply
-- statement:
--   The Approximable Map construction uses the outer Op apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition53.lean#L71-L74
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition53.lean#L71-L74

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_0e.hex_ef.Def_Scott1980_Neighborhood_Proposition53
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.outerOp_apply (τ : ApproximableMap (prod V₀ V₁) V₀) (σ : ApproximableMap (prod V₀ V₁) V₁)
    (y : V₁.Element) :
    (outerOp τ σ).toElementMap y = σ.toElementMap (pair ((secFixX τ).toElementMap y) y) := by sorry
