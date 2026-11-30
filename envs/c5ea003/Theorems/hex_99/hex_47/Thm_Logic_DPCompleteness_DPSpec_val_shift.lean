-- Prove2me | Theorems.hex_99.hex_47.Thm_Logic_DPCompleteness_DPSpec_val_shift
-- name    : Logic.DPCompleteness.DPSpec.val_shift
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T14:25:33.010191+00:00
-- url     : https://prove2.me/theorems/99475c46-6261-4450-88e0-994fb6cc0310
-- title:
--   Equivariance of the DP optimum.
-- statement:
--   **Equivariance of the DP optimum.** A uniform shift of the data shifts the value function
--   by exactly `a + n • b`.
--
--   ```lean
--   theorem Logic.DPCompleteness.DPSpec.val_shift(D : DPSpec S W) (a b : W) :
--       ∀ (n : ℕ) (s : S), (D.shift a b).val n s = D.val n s + (a + n • b) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Logic/DPCompletenessStability.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Logic/DPCompletenessStability.lean#L41

-- Thm stub generated from Logic/DPCompletenessStability.lean
import Mathlib
import Definitions.hex_e8.hex_a2.Def_Logic_DPCompleteness
import Definitions.hex_32.hex_bc.Def_Logic_DPCompletenessStability
/-
# Stability of the DP value function under perturbation of the specification

The completeness theorem of `Logic.DPCompleteness` says the DP value is the exact optimum over
all labellings.  This file quantifies how that optimum reacts to perturbing the data.

* `DPSpec.shift` uniformly shifts the initial weights by `a` and every transition weight by `b`;
  `DPSpec.val_shift` shows the value function shifts by exactly `a + n • b` — the DP optimum is
  *equivariant* for the additive action of constants.
* `DPSpec.abs_val_sub_le` is the resulting Lipschitz stability bound: if two specifications
  differ by at most `a` on initial weights and at most `b` on transition weights, their value
  functions differ by at most `a + n • b` at horizon `n`.
* `DPSpec.near_optimal_transfer` turns this into a robustness statement about *runs*: a DP run
  computed for a perturbed model is within `2 • (a + n • b)` of the true optimum.  Combined with
  completeness this says the DP is not merely exact, but *stably* exact.

The weight monoid here is a linearly ordered additive commutative group (e.g. `ℤ`, `ℚ`, `ℝ`).
-/


open Logic.DPCompleteness

open DPSpec


variable {S W : Type*} [AddCommMonoid W] [Fintype S] [Nonempty S] [LinearOrder W] [AddLeftMono W]

theorem Logic.DPCompleteness.DPSpec.val_shift(D : DPSpec S W) (a b : W) :
    ∀ (n : ℕ) (s : S), (D.shift a b).val n s = D.val n s + (a + n • b) := by sorry
