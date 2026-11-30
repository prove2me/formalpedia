-- Prove2me | Theorems.hex_e2.hex_79.Thm_Scott1980_Neighborhood_curryComb_rel_recDecidable
-- name    : Scott1980.Neighborhood.curryComb_rel_recDecidable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:13.991391+00:00
-- url     : https://prove2.me/theorems/e2799f48-e94a-5adf-89fa-cca6fbd6ce9a
-- title:
--   Neighborhood: curry Comb rel rec Decidable
-- statement:
--   **Exercise 7.16 — `curry` is a *recursive* set.** Relative to the function-space presentations
--   `PA` of `(𝒟₀×𝒟₁→𝒟₂)` and `PB` of `(𝒟₀→(𝒟₁→𝒟₂))` (and the inner one `Pc` of `(𝒟₁→𝒟₂)`) built by
--   Theorem 7.5, the `curry` combinator's neighbourhood relation is **recursively decidable**:
--
--     `Xenum_PA n curryComb Xenum_PB m  ⟺  gNb m = 1 → ∀ e ∈ ⟦m⟧, gNc e₂ = 1 →
--                                             ∀ e' ∈ ⟦e₂⟧, X_PA n ⊆ X_PA (curryStepCode e₁ e')`,
--
--   a bounded double-`∀` over the coded entry-lists of the recursively *decidable* function-space
--   inclusion. So `curry` is a recursive set — exactly as for `eval`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise716.lean#L136-L220
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise716.lean#L136-L220

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_99.hex_a3.Def_Scott1980_Neighborhood_Exercise716
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.curryComb_rel_recDecidable
    (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
    (P₂ : ComputablePresentation V₂) (gNa gNb gNc : ℕ → ℕ)
    (PA : ComputablePresentation (funSpace (prod V₀ V₁) V₂))
    (PB : ComputablePresentation (funSpace V₀ (funSpace V₁ V₂)))
    (Pc : ComputablePresentation (funSpace V₁ V₂))
    (hPAX : PA.X = Xenum (prodPresentation P₀ P₁) P₂ gNa)
    (hPBX : PB.X = Xenum P₀ Pc gNb)
    (hPcX : Pc.X = Xenum P₁ P₂ gNc)
    (hgNa : ∀ c, gNa c = 1 ↔
      (stepFun (funListOf (prodPresentation P₀ P₁) P₂ (decodeList c))
        : Set (ApproximableMap (prod V₀ V₁) V₂)).Nonempty)
    (hgNc : ∀ c, gNc c = 1 ↔
      (stepFun (funListOf P₁ P₂ (decodeList c)) : Set (ApproximableMap V₁ V₂)).Nonempty)
    (hgNbp : Nat.Primrec gNb) (hgNcp : Nat.Primrec gNc) :
    RecDecidable₂ (fun n m => (curryC V₀ V₁ V₂).rel (PA.X n) (PB.X m)) := by sorry
