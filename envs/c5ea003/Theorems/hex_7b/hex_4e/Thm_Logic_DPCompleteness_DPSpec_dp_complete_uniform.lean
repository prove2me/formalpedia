-- Prove2me | Theorems.hex_7b.hex_4e.Thm_Logic_DPCompleteness_DPSpec_dp_complete_uniform
-- name    : Logic.DPCompleteness.DPSpec.dp_complete_uniform
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T14:26:03.885018+00:00
-- url     : https://prove2.me/theorems/7b4edc52-3f2d-4663-8b79-f1a7fb44d1bb
-- title:
--   Completeness (uniform form).
-- statement:
--   **Completeness (uniform form).** There is a *single* DP run dominating every labelling.
--
--   ```lean
--   theorem Logic.DPCompleteness.DPSpec.dp_complete_uniform(D : DPSpec S W) (n : ℕ) :
--       ∃ g : ℕ → S, D.IsDPRun n g ∧ ∀ f : ℕ → S, D.score f n ≤ D.score g n := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Logic/DPCompleteness.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Logic/DPCompleteness.lean#L223

-- Thm stub generated from Logic/DPCompleteness.lean
import Mathlib
import Definitions.hex_e8.hex_a2.Def_Logic_DPCompleteness
/-
# Completeness of Dynamic Programming: every labelling is dominated by some DP run

This file develops, from scratch, a general theory of *layered dynamic programming*
(the Viterbi / Bellman shortest-path schema) over an arbitrary finite state space `S`
and an arbitrary linearly ordered cancellative additive monoid `W` of weights, and
proves the **completeness theorem**:

> every labelling `f : ℕ → S` is dominated by some DP run `g`, i.e. there is a `g`
> all of whose prefixes are DP-optimal and whose total score is at least that of `f`.

Together with the dual **soundness** statement (every DP run is an honest labelling whose
score is exactly the DP value) this gives an exactness theorem: the DP value function is
the greatest element of the set of achievable labelling scores.

We additionally prove
* the **Bellman optimality principle** (`IsDPRun` is inherited by every prefix of an
  end-optimal labelling),
* the **forward-backward decomposition** relating the forward value function to a
  backward value function at any intermediate stage,
* **monotonicity** of the value function in the specification.

Everything is stated for a general weight monoid, so it specialises simultaneously to
max-plus (longest path), min-plus (shortest path, by using the order dual), and
Viterbi-style probabilistic decoding.
-/


open Logic.DPCompleteness

/-! ## Generic `sup'` lemmas -/


variable {ι W : Type*} [LinearOrder W] [AddCommMonoid W] [AddLeftMono W]




/-! ## The DP specification -/


open DPSpec

variable {S W : Type*} [AddCommMonoid W]






variable [Fintype S] [Nonempty S] [LinearOrder W]




variable [AddLeftMono W]



/-! ## DP runs -/






variable [Fintype S] [Nonempty S] [LinearOrder W] [IsOrderedCancelAddMonoid W]



/-! ## Existence of DP runs -/


variable [Fintype S] [Nonempty S] [LinearOrder W] [IsOrderedCancelAddMonoid W]

theorem Logic.DPCompleteness.DPSpec.dp_complete_uniform(D : DPSpec S W) (n : ℕ) :
    ∃ g : ℕ → S, D.IsDPRun n g ∧ ∀ f : ℕ → S, D.score f n ≤ D.score g n := by sorry
