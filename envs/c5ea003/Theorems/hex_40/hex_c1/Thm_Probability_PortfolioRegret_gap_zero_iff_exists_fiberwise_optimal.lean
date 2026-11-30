-- Prove2me | Theorems.hex_40.hex_c1.Thm_Probability_PortfolioRegret_gap_zero_iff_exists_fiberwise_optimal
-- name    : Probability.PortfolioRegret.gap_zero_iff_exists_fiberwise_optimal
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-10T23:58:27.379376+00:00
-- url     : https://prove2.me/theorems/40c19315-5e00-43fd-be5e-f1d9d2d683f7
-- title:
--   The correct converse of `no_dial_edge`.
-- statement:
--   **The correct converse of `no_dial_edge`.**  An optimised dial gains nothing
--   if and only if some *single* member minimises the conditional cost on every fiber
--   of the observation.  A measured `Δ = 0.000` therefore certifies the existence of a
--   fiberwise champion — and nothing more; in particular it does not certify that the
--   observation carries no information (see `gap_zero_not_epsInvisible`).
--
--   ```lean
--   theorem Probability.PortfolioRegret.gap_zero_iff_exists_fiberwise_optimal[Fintype Ω] [Fintype O] [DecidableEq O]
--       [Fintype S] [Nonempty S] (w : Ω → ℚ) (cost : Ω → S → ℚ) (obs : Ω → O) :
--       dialValue w cost obs = bestConstant w cost ↔
--         ∃ s : S, ∀ o : O, fiberVal w cost obs o s = univ.inf' univ_nonempty (fiberVal w cost obs o) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Probability/PortfolioNullDial.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Probability/PortfolioNullDial.lean#L92

-- Thm stub generated from Probability/PortfolioNullDial.lean
import Mathlib
import Definitions.hex_f8.hex_47.Def_Probability_PortfolioDialEdge
import Definitions.hex_8e.hex_3d.Def_Probability_PortfolioEpsInvisible
import Definitions.hex_6a.hex_1c.Def_Probability_PortfolioNullDial
import Definitions.hex_91.hex_ee.Def_Probability_PortfolioRegretCore
/-
Copyright (c) 2026 Harmonic. All rights reserved.
Released under Apache 2.0 license.

# What a null dial measurement actually certifies

Sixth cycle of the portfolio programme.  `Probability.PortfolioRegretCore` proves
that an *invisible* observation gives no scheduling edge (`no_dial_edge`), and
`Probability.PortfolioEpsInvisible` makes that quantitative and shows that the
naive converse fails: a measured dial gain of `0` does **not** imply that the
observation is `ε`-invisible.  The obvious question left open by that cycle is
what a null measurement *does* certify.  This file answers it exactly.

Main results.

* `fiberRegret_eq`, `gap_eq_inf_fiberRegret` — the dial gain
  `bestConstant - dialValue` equals the *smallest fiberwise regret* of a member,
  `min_s ∑_o (fiberVal o s - min_t fiberVal o t)`.  The scheduling gap is thus an
  exact optimisation over members, not merely bounded by one.
* `gap_zero_iff_exists_fiberwise_optimal` — **the correct converse.**  The dial
  gain vanishes **iff** some single member minimises the conditional cost on
  *every* fiber.  So the measured `Δ = 0.000` certifies exactly a fiberwise
  champion; it certifies neither invisibility of the observation nor absence of
  member-discriminating information.  (Direction 1 of `FUTURE_DIRECTIONS.md`,
  answered in the corrected — centred, i.e. difference-based — form.)
* `min_sum_sub_sum_min`, `two_member_gap` — for a two-member portfolio the gain
  is *exactly* `min` of the two **swap masses** `∑_o (fiberVal o s - fiberVal o t)^+`:
  a dial earns precisely the smaller of the two directions in which the members
  trade places, and `two_member_dial_edge_iff` turns this into a decidable test.
* `swap_hidden_by_third_member` — the pair certificate is *not* visible at the
  portfolio level: an explicit three-member portfolio has gain exactly `0` while
  two of its members swap with positive mass on the fibers.  A null dial hides
  arbitrarily much pairwise structure behind a dominating third member.
* `dialValueOn_erase_of_fiberwise_dominates`,
  `bestConstantOn_erase_of_fiberwise_dominates` — **fiberwise dominance is an
  elimination certificate**: deleting a member that is beaten on every fiber
  changes neither the optimal dial value nor the best static value.  This is the
  safe middle rung between the pointwise test of
  `Probability.PortfolioElimination` and the unsafe mean comparison refuted there.

Everything is finite and rational.
-/

open Probability.PortfolioRegret

open Finset

variable {Ω O S : Type*}

/-! ## The dial gain as an optimisation over members -/

theorem Probability.PortfolioRegret.gap_zero_iff_exists_fiberwise_optimal[Fintype Ω] [Fintype O] [DecidableEq O]
    [Fintype S] [Nonempty S] (w : Ω → ℚ) (cost : Ω → S → ℚ) (obs : Ω → O) :
    dialValue w cost obs = bestConstant w cost ↔
      ∃ s : S, ∀ o : O, fiberVal w cost obs o s = univ.inf' univ_nonempty (fiberVal w cost obs o) := by sorry
