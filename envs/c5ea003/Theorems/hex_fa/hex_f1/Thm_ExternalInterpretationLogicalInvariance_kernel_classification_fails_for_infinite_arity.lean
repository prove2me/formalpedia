-- Prove2me | Theorems.hex_fa.hex_f1.Thm_ExternalInterpretationLogicalInvariance_kernel_classification_fails_for_infinite_arity
-- name    : ExternalInterpretationLogicalInvariance.kernel_classification_fails_for_infinite_arity
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T01:51:52.267583+00:00
-- url     : https://prove2.me/theorems/faf1864e-bc0f-4f1b-bbfe-a8a58bcfbda1
-- title:
--   Sharpness of the kernel classification.
-- statement:
--   **Sharpness of the kernel classification.**  For an infinite arity the
--   classification fails: surjectivity of a sequence is a recoverable interpretation
--   of `ℕ`-indexed tuples which is *not* determined by the kernel — the injective
--   sequences `n ↦ 2n` and `n ↦ n` share a kernel but differ in surjectivity.  So
--   the finiteness of the index type in `perm_tuple_recoverable_iff_kernel` cannot be
--   dropped.
--
--   ```lean
--   theorem ExternalInterpretationLogicalInvariance.kernel_classification_fails_for_infinite_arity:
--       Recoverable (Equiv.Perm ℕ) surjInterp ∧
--         ¬ (∀ f g : ℕ → ℕ, (∀ i j, f i = f j ↔ g i = g j) → surjInterp f = surjInterp g) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Applications/ExternalInterpretationLogicalInvariance.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Applications/ExternalInterpretationLogicalInvariance.lean#L181

-- Thm stub generated from Applications/ExternalInterpretationLogicalInvariance.lean
import Mathlib
import Definitions.hex_19.hex_e5.Def_Applications_ExternalInterpretationDefinability
import Definitions.hex_4d.hex_ab.Def_Applications_ExternalInterpretationLogicalInvariance
/-
# The Definability Boundary, III: Logical Invariance and Quantitative Meaning Loss

This file continues `Catalog/Applications/ExternalInterpretationDefinability.lean`
and `Catalog/Applications/ExternalInterpretationGraphs.lean`.

The previous files classified *unary* external interpretations.  Here we push the
classification to interpretations of **tuples**, where the answer becomes a sharp
syntactic statement: under the full symmetric group of a model of *any*
cardinality, an interpretation of finitely many coordinates is recoverable from
structural truth exactly when it depends only on the *kernel* of the tuple — i.e.
only on which coordinates are equal.  This is the formal form of the classical
dictum that the only purely logical (permutation-invariant) notions are the ones
built from equality.  The finiteness of the *arity* is essential and is shown to
be so.

* **Part A — Transport.**  `exists_perm_of_kernel_eq` : two finitely-indexed
  tuples with the same equality pattern are carried onto each other by a
  permutation of the carrier (built by extending the induced bijection between
  their finite ranges, splitting on whether the carrier is finite or infinite).
* **Part B — Logical invariance.**  `perm_tuple_recoverable_iff_kernel` : a tuple
  interpretation is recoverable iff it factors through the kernel; and
  `kernel_classification_fails_for_infinite_arity` shows that for infinitely many
  coordinates this fails — surjectivity of a sequence is recoverable but not
  kernel-determined.
* **Part C — Binary case and a concrete collision.**  `perm_pair_recoverable_iff`
  specialises to binary interpretations: only equality survives.  Consequently
  the *order* relation on `Fin 3` is not recoverable
  (`lt_not_recoverable`) — the meaning-collision phenomenon at the level of
  relations rather than points.
* **Part D — Quantitative meaning loss.**  `card_interpretations_split` factors
  the total number of interpretations as (recoverable ones) × (a pure loss
  factor), and `card_recoverable_lt` shows the loss is strict as soon as one
  orbit is non-trivial and there are at least two meanings.
-/


open ExternalInterpretationLogicalInvariance

open MulAction ExternalInterpretationDefinability

universe u v w

/-! ## Part A — Transporting tuples with the same equality pattern -/


/-! ## Part B — Logical invariance for tuple interpretations -/



/-! ## Part C — Binary interpretations: only equality survives -/




/-! ### Sharpness: the arity must be finite -/

theorem ExternalInterpretationLogicalInvariance.kernel_classification_fails_for_infinite_arity:
    Recoverable (Equiv.Perm ℕ) surjInterp ∧
      ¬ (∀ f g : ℕ → ℕ, (∀ i j, f i = f j ↔ g i = g j) → surjInterp f = surjInterp g) := by sorry
