-- Prove2me | Theorems.hex_ea.hex_8c.Thm_P2M_Scott1980_Neighborhood_osumOutMap__isComputable_901f8d1a42cd
-- name    : P2M_Scott1980_Neighborhood_osumOutMap__isComputable_901f8d1a42cd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:22:06.700151+00:00
-- url     : https://prove2.me/theorems/ea8c226b-af6b-539f-bf54-2af613ade107
-- title:
--   P2 M Scott1980 Neighborhood osum Out Map  is Computable 901f8d1a42cd: P2 M Scott1980 Neighborhood osum Out Map  is Computable 901f8d1a42cd
-- statement:
--   **`out₀` is computable.** `(osumEnum n) (out₀) X⁰_m ↔ leftPart (osumEnum n) ⊆ X⁰_m`; the left
--   part is `X⁰_{n.2}` on a proper left copy and `Δ₀` on a right copy / the master, so the relation is
--   `incl` against either `n.2` or the master index `k₀` (`X⁰_{k₀} = Δ₀`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L1259-L1288
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L1259-L1288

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
variable {h₀ h₁}
variable (P₀ P₁)

theorem P2M_Scott1980_Neighborhood_osumOutMap__isComputable_901f8d1a42cd :
    IsComputableMapS (osumPresentation h₀ h₁ (P₀ := P₀) (P₁ := P₁)) P₀.toScott osumOutMap₀ := by sorry

alias «Scott1980».«Neighborhood».«osumOutMap₀_isComputable» := P2M_Scott1980_Neighborhood_osumOutMap__isComputable_901f8d1a42cd
