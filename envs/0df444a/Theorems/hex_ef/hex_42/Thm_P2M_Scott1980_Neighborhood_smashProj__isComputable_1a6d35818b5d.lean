-- Prove2me | Theorems.hex_ef.hex_42.Thm_P2M_Scott1980_Neighborhood_smashProj__isComputable_1a6d35818b5d
-- name    : P2M_Scott1980_Neighborhood_smashProj__isComputable_1a6d35818b5d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:21:36.773279+00:00
-- url     : https://prove2.me/theorems/ef42b2fb-95d8-5faa-bf4d-14f909571a11
-- title:
--   P2 M Scott1980 Neighborhood smash Proj  is Computable 1a6d35818b5d: P2 M Scott1980 Neighborhood smash Proj  is Computable 1a6d35818b5d
-- statement:
--   **The smash projection `p₀` is computable.** `(smashEnum n) p₀ X⁰_m ↔ X⁰_{effL n} ⊆ X⁰_m`
--   (`smashEnum_eq_eff` rewrites `Sum.inl ⁻¹' (smashEnum n)` to the effective left factor), a recursive
--   slice of `incl_computable`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L627-L661
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L627-L661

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
  (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {P₀ P₁}
variable (P₀ P₁)

theorem P2M_Scott1980_Neighborhood_smashProj__isComputable_1a6d35818b5d :
    IsComputableMapS (smashPresentation P₀ P₁) P₀.toScott (smashProj₀ V₀ V₁) := by sorry

alias «Scott1980».«Neighborhood».«smashProj₀_isComputable» := P2M_Scott1980_Neighborhood_smashProj__isComputable_1a6d35818b5d
