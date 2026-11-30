-- Prove2me | Theorems.hex_f2.hex_ea.Thm_P2M_Scott1980_Neighborhood_proj__isComputable_fdd94376844f
-- name    : P2M_Scott1980_Neighborhood_proj__isComputable_fdd94376844f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:54:33.219133+00:00
-- url     : https://prove2.me/theorems/f2eaef47-35cb-51de-9288-7c9a5ad81b18
-- title:
--   P2 M Scott1980 Neighborhood proj  is Computable fdd94376844f: P2 M Scott1980 Neighborhood proj  is Computable fdd94376844f
-- statement:
--   **Theorem 7.4 (Scott 1981, PRG-19) — `proj₀` is computable.** `(Xₙ⁰ ∪ Xₘ¹) p₀ X⁰_k ↔ Xₙ⁰ ⊆ X⁰_k`,
--   a recursive slice of `incl_computable`, hence r.e.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L146-L154
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L146-L154

import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem P2M_Scott1980_Neighborhood_proj__isComputable_fdd94376844f (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁) :
    IsComputableMap (prodPresentation P₀ P₁) P₀ (proj₀ V₀ V₁) := by sorry

alias «Scott1980».«Neighborhood».«proj₀_isComputable» := P2M_Scott1980_Neighborhood_proj__isComputable_fdd94376844f
