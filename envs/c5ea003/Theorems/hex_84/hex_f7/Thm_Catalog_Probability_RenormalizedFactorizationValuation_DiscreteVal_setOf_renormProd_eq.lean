-- Prove2me | Theorems.hex_84.hex_f7.Thm_Catalog_Probability_RenormalizedFactorizationValuation_DiscreteVal_setOf_renormProd_eq
-- name    : Catalog.Probability.RenormalizedFactorizationValuation.DiscreteVal.setOf_renormProd_eq
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-13T04:37:57.053529+00:00
-- url     : https://prove2.me/theorems/84f7b311-492c-4338-8a14-7c21c4654016
-- title:
--   Set-level form of `realizable_iff`.
-- statement:
--   Set-level form of `realizable_iff`.
--
--   ```lean
--   theorem Catalog.Probability.RenormalizedFactorizationValuation.DiscreteVal.setOf_renormProd_eq(k : ℤ) (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℤ) :
--       {g : G | ∃ f, HasProfile V m d f ∧ renormProd V k m f = g}
--         = {g : G | V.val g = k + ∑ i ∈ range m, d i} := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Speculative/AutoResearch/RenormalizedFactorizationValuation.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Speculative/AutoResearch/RenormalizedFactorizationValuation.lean#L176

-- Thm stub generated from Speculative/AutoResearch/RenormalizedFactorizationValuation.lean
import Mathlib
import Definitions.hex_03.hex_56.Def_Speculative_AutoResearch_RenormalizedFactorizationValuation
/-
# Renormalized factorization over an arbitrary discretely valued group (Cycle 4)

This file closes two of the open conjectures listed in `FUTURE_DIRECTIONS.md` for the
Conjecture-C thread of `Catalog/Probability/RenormalizedNormalizedFactorization.lean`:

* **C4 (transfer to other valued fields).**  Nothing in the Laurent-series proof uses the
  coefficientwise structure of `LaurentSeries K`.  All that is needed is a commutative group
  `G` (the group of units of the field), a homomorphism `val : G → ℤ`, and a uniformizer
  `π` with `val π = 1`.  This is packaged as `DiscreteVal G`.  In this generality:
  `realizable_iff` — for every `m ≥ 1`, every integer exponent `k` and every pole profile
  `d`, the set of `π ^ k * ∏_{i < m} f i` with `val (f i) = d i` is exactly the level set
  `{g | val g = k + ∑_{i<m} d i}`.
* **C1 (rigidity index).**  The fibre of the renormalized-product map over a realizable `g`
  is a torsor under the group of "twists" (`fibreEquivTwist`), and that twist group is in
  bijection with `Fin (m-1)` copies of the valuation-zero subgroup (`twistEquivPi`).  Hence
  `card_factorizations`: the fibre has exactly `#{u | val u = 0} ^ (m-1)` elements — the
  rigidity index is `m - 1`, so the fibre is a singleton **iff** `m = 1`
  (`rigidity_dichotomy`).

The two instantiations proved at the end are genuinely different worlds:

* `laurentVal K` — the Laurent series field `LaurentSeries K` over any field `K`, recovering
  the results of the companion file;
* `padicVal p` — the `p`-adic numbers `ℚ_[p]`, where the same dichotomy is new.

No `sorry`, no `native_decide`, no new axioms.
-/

open Catalog.Probability.RenormalizedFactorizationValuation

open Finset

variable {G : Type*} [CommGroup G]

/-! ## The abstract setting: a `ℤ`-valued valuation with a uniformizer -/


open DiscreteVal

variable (V : DiscreteVal G)








/-! ## Renormalized products and their fibres -/

theorem Catalog.Probability.RenormalizedFactorizationValuation.DiscreteVal.setOf_renormProd_eq(k : ℤ) (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℤ) :
    {g : G | ∃ f, HasProfile V m d f ∧ renormProd V k m f = g}
      = {g : G | V.val g = k + ∑ i ∈ range m, d i} := by sorry
