-- Prove2me | Theorems.hex_57.hex_c7.Thm_ForkPinning_mutualInfo_lt_entropy_of_not_determines
-- name    : ForkPinning.mutualInfo_lt_entropy_of_not_determines
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-10T23:35:51.515304+00:00
-- url     : https://prove2.me/theorems/57c72ed0-c9de-400c-aced-8f4b9765cf19
-- title:
--   If `X` does not determine `Y`, the pinning is strictly partial.
-- statement:
--   If `X` does **not** determine `Y`, the pinning is strictly partial.
--
--   ```lean
--   theorem ForkPinning.mutualInfo_lt_entropy_of_not_determines(X : Ω → κ) (Y : Ω → β)
--       (h : ¬ Determines X Y) : mutualInfo X Y < H Y := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Probability/ForkPinningCore.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Probability/ForkPinningCore.lean#L261

-- Thm stub generated from Probability/ForkPinningCore.lean
import Mathlib
import Definitions.hex_5f.hex_7e.Def_Probability_ForkPinningCore
/-
# Fork pinning: a finite information-theoretic core

This file develops, from scratch, the small amount of finite information theory needed to
state and prove the **fork-pinning criterion**:

> a binary "fork" (a two-valued statistic of a Frobenius element) is congruence-pinned by a
> Dirichlet character exactly when it factors through the abelianization of the Galois group.

The probabilistic model is the uniform measure on a finite type `Ω` (which, in the arithmetic
application, is the Galois group of the splitting field; Chebotarev equidistribution turns
"a random prime" into "a uniformly random Frobenius element").

Main results:

* `ForkPinning.negMulLog_sum_le` / `negMulLog_sum_lt` : super-additivity of `x ↦ -x log x`
  on non-negative families, with the strict form.
* `ForkPinning.entropy_le_entropy_joint` : `H X ≤ H (X, Y)` (conditional entropy is non-negative).
* `ForkPinning.pinned_iff_determines` : `I(X;Y) = H Y ↔ X determines Y`  — the pinning criterion.
* `ForkPinning.mutualInfo_le_entropy` : `I(X;Y) ≤ H Y`.
* `ForkPinning.mutualInfo_nonneg` : `0 ≤ I(X;Y)` (Gibbs / sub-additivity of entropy).
* `ForkPinning.mutualInfo_eq_zero_of_indep` : independence ⇒ flat fork.
* `ForkPinning.mutualInfo_const_left` : a constant statistic carries no information
  (the "within-face fork is flat" mechanism).
-/


open ForkPinning

open Finset Real

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
variable {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]

/-! ## Basic definitions: uniform measure, entropy, mutual information -/







/-! ## Elementary probability facts -/






/-! ## Super-additivity of `negMulLog` -/




/-! ## Conditional entropy is non-negative -/



/-! ## The pinning criterion -/

theorem ForkPinning.mutualInfo_lt_entropy_of_not_determines(X : Ω → κ) (Y : Ω → β)
    (h : ¬ Determines X Y) : mutualInfo X Y < H Y := by sorry
