-- Prove2me | Theorems.hex_0c.hex_67.Thm_BonferroniMarginals_card_powerset_filter_parity
-- name    : BonferroniMarginals.card_powerset_filter_parity
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T19:26:25.737734+00:00
-- url     : https://prove2.me/theorems/0c67e30f-4b71-41d9-a781-b03a4edb83a5
-- title:
--   Half of the subsets of a nonempty finite set have any prescribed size parity.
-- statement:
--   Half of the subsets of a nonempty finite set have any prescribed size parity.
--
--   ```lean
--   theorem BonferroniMarginals.card_powerset_filter_parity{α : Type*} [DecidableEq α] (C : Finset α)
--       (hC : C.Nonempty) (c : ℕ) :
--       (C.powerset.filter (fun U => (U.card + c) % 2 = 0)).card = 2 ^ (C.card - 1) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `MachineLearning/BonferroniMarginals/HigherOrderNecessity.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/MachineLearning/BonferroniMarginals/HigherOrderNecessity.lean#L57

-- Thm stub generated from MachineLearning/BonferroniMarginals/HigherOrderNecessity.lean
import Mathlib
import Definitions.hex_48.hex_cb.Def_MachineLearning_BonferroniMarginals_HigherOrderNecessity
import Definitions.hex_44.hex_bc.Def_MachineLearning_BonferroniMarginals_MarginalIndeterminacy

/-!
# Every marginal order below `k` is insufficient for `k` sets

`MarginalIndeterminacy.lean` exhibits three sets whose first- and second-order
marginals coincide but whose unions differ, showing that the Bonferroni
machinery can never be upgraded to an identity.  That example leaves open the
obvious escape route: *maybe order `3`, or order `17`, always suffices.*

This file closes the escape route completely.  For **every** `k ≥ 1` we build
two families of `k` sets, `plainFam k` and `parityFam k`, on a common ground set
of `2^(k+1)` points such that

* all joint marginals of order `< k` agree —
  `jointFail_card_eq_of_ne_univ`: `|⋂_{i ∈ T} Aᵢ| = |⋂_{i ∈ T} Bᵢ|` for every
  `T ≠ univ`;
* the top-order marginal differs (`jointFail_card_univ_ne`), and
* the unions differ (`card_cover_ne`), one being odd and the other even.

Hence `marginal_order_lt_insufficient`: no functional of the marginals of order
`< k` can compute the union of `k` sets, for any `k ≥ 1`.  Together with
`card_cover_eq_of_all_inf_card_eq` (inclusion–exclusion), the marginal order
threshold for a family of `k` sets is **exactly `k`**.

## The construction

Ground set `Ω = Finset (Fin k) × Bool`: two labelled copies of every subset of
`Fin k`.

* `plainFam k i = {(S, false) | i ∈ S}` — one copy of each subset containing `i`.
* `parityFam k i = {(S, b) | i ∈ S, |S| ≡ k (mod 2)}` — *two* copies of the
  subsets of the correct size parity.

Writing `w(S)` for the number of ground points sitting over `S`, the two
families have weight functions `1` and `1 + (−1)^{k−|S|}`; the perturbation
`δ(S) = (−1)^{k−|S|}` has vanishing "upper sums" `∑_{S ⊇ T} δ(S) = 0` for all
`T ≠ univ`, by the alternating binomial identity — and this is exactly the
statement that all marginals of order `< k` are unchanged.  The perturbation is
invisible below order `k` and flips the parity of the union.
-/

open BonferroniMarginals

open Finset

/-! ## Joint marginals of arbitrary order -/


/-! ## Counting subsets with a prescribed size parity -/

theorem BonferroniMarginals.card_powerset_filter_parity{α : Type*} [DecidableEq α] (C : Finset α)
    (hC : C.Nonempty) (c : ℕ) :
    (C.powerset.filter (fun U => (U.card + c) % 2 = 0)).card = 2 ^ (C.card - 1) := by sorry
