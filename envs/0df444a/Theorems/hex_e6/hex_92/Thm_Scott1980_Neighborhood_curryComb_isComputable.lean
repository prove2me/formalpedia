-- Prove2me | Theorems.hex_e6.hex_92.Thm_Scott1980_Neighborhood_curryComb_isComputable
-- name    : Scott1980.Neighborhood.curryComb_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:22:48.212049+00:00
-- url     : https://prove2.me/theorems/e692ea6b-4022-51be-8a8c-6cc658d00e31
-- title:
--   Neighborhood: curry Comb is Computable
-- statement:
--   **Exercise 7.16 — `curry` is computable, and in fact a recursive set.** If `𝒟₀, 𝒟₁, 𝒟₂` are
--   effectively given, then there are computable presentations of `(𝒟₀×𝒟₁→𝒟₂)` and `(𝒟₀→(𝒟₁→𝒟₂))`
--   relative to which the `curry` combinator's neighbourhood relation is **recursively decidable**
--   (`RecDecidable₂`) — hence `curry` is a computable map (`IsComputableMap`, the r.e. condition of
--   Definition 7.2). The answer to Scott's question: `curry` is a *recursive* set, not merely r.e.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise716.lean#L227-L278
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise716.lean#L227-L278

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_99.hex_a3.Def_Scott1980_Neighborhood_Exercise716
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.curryComb_isComputable
    (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
    (P₂ : ComputablePresentation V₂) :
    ∃ (PA : ComputablePresentation (funSpace (prod V₀ V₁) V₂))
      (PB : ComputablePresentation (funSpace V₀ (funSpace V₁ V₂))),
      RecDecidable₂ (fun n m => (curryC V₀ V₁ V₂).rel (PA.X n) (PB.X m)) ∧
        IsComputableMap PA PB (curryC V₀ V₁ V₂) := by sorry
