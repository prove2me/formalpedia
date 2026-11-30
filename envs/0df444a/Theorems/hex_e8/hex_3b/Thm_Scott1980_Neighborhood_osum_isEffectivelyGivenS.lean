-- Prove2me | Theorems.hex_e8.hex_3b.Thm_Scott1980_Neighborhood_osum_isEffectivelyGivenS
-- name    : Scott1980.Neighborhood.osum_isEffectivelyGivenS
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:22:36.956829+00:00
-- url     : https://prove2.me/theorems/e83bca53-b353-452d-a94f-cb400b1d828a
-- title:
--   Neighborhood: osum is Effectively Given S
-- statement:
--   **Exercise 7.15 (Scott 1981, PRG-19) — the coalesced sum `𝒟₀ ⊕ 𝒟₁` is effectively given.**
--   (Scott's Definition 7.1; the only classical input is the enumeration's properness branch.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L1074-L1077
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L1074-L1077

import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
open Exercise510
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  (h₀ : ∀ X, V₀.mem X → X.Nonempty) (h₁ : ∀ Y, V₁.mem Y → Y.Nonempty)
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {P₀ P₁}
include h₀ h₁

theorem Scott1980.Neighborhood.osum_isEffectivelyGivenS (e₀ : V₀.IsEffectivelyGiven) (e₁ : V₁.IsEffectivelyGiven) :
    (osum h₀ h₁).IsEffectivelyGivenS := by sorry
