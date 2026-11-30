-- Prove2me | Theorems.hex_3b.hex_14.Thm_ProofSpace_orderParameter_gt_half_iff
-- name    : ProofSpace.orderParameter_gt_half_iff
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T14:41:14.520923+00:00
-- url     : https://prove2.me/theorems/3b14faa7-44bd-4577-a025-a511f1ea8b40
-- title:
--   A positive imbalance is exactly an order parameter strictly above one half.
-- statement:
--   A positive imbalance is exactly an order parameter strictly above one half.
--
--   ```lean
--   theorem ProofSpace.orderParameter_gt_half_iff{p u : ℕ} (htotal : 0 < p + u) :
--       (1 / 2 : ℚ) < orderParameter p u ↔ u < p := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Logic/ProofSpaceTransition.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Logic/ProofSpaceTransition.lean#L96

-- Thm stub generated from Logic/ProofSpaceTransition.lean
import Mathlib
import Definitions.hex_7b.hex_0a.Def_Logic_ProofSpaceTransition

/-!
# A discrete Gödel threshold in finite proof space

This file gives a precise finite model of the proposed phase-transition picture.
At cutoff `n`, `provable n` and `unprovable n` count the two classes of statements
seen so far.  Their difference is the signed order parameter.  The main theorem
shows that, whenever this difference starts positive and ends nonpositive, there
is a unique first cutoff at which the provable majority disappears.  Under a
strict-decrease hypothesis, the sign change is permanent and its location is
unique.

This is deliberately a theorem about an abstract enumeration: incompleteness
alone does not imply any particular asymptotic density or power law without a
choice of syntax, length function, and probability measure.
-/

open ProofSpace

theorem ProofSpace.orderParameter_gt_half_iff{p u : ℕ} (htotal : 0 < p + u) :
    (1 / 2 : ℚ) < orderParameter p u ↔ u < p := by sorry
