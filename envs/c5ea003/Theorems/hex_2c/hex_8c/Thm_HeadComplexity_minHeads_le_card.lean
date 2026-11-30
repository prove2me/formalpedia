-- Prove2me | Theorems.hex_2c.hex_8c.Thm_HeadComplexity_minHeads_le_card
-- name    : HeadComplexity.minHeads_le_card
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T19:36:50.049179+00:00
-- url     : https://prove2.me/theorems/2c8c2925-7a6f-4ba8-ad70-f1ba67ba6aca
-- title:
--   The catalog's exact lookup construction is itself a value-sum model with `|X|` heads,
-- statement:
--   The catalog's exact lookup construction is itself a value-sum model with `|X|` heads,
--   so the head complexity never exceeds the size of the domain.
--
--   ```lean
--   theorem HeadComplexity.minHeads_le_card[DecidableEq X] (f : X → Y → ℝ) :
--       minHeads f ≤ Fintype.card X := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `MachineLearning/TransformerUniversality/HeadComplexity.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/MachineLearning/TransformerUniversality/HeadComplexity.lean#L121

-- Thm stub generated from MachineLearning/TransformerUniversality/HeadComplexity.lean
import Mathlib
import Definitions.hex_56.hex_9e.Def_MachineLearning_TransformerUniversality_HeadComplexity

/-!
# Exact head complexity of the attention lookup architecture

The catalog file `Catalog/MachineLearning/TransformerArchitecture.lean` realizes an arbitrary
function on a finite domain using **one head per possible input**, and explicitly flags the
resulting head count as a defect.  This file settles the question exactly.

A *value-sum architecture with `H` heads* computes
`model x = ∑ h : Fin H, c h x • v h`,
where the scalar gates `c h : X → ℝ` may be arbitrary (this is more general than attention:
softmax gates, bilinear gates, or any nonlinear gate are all special cases) and the `H` value
vectors `v h` are input-independent.  The catalog architecture is the special case
`c a x = ⟦x = a⟧`, `v a = f a`, with `H = |X|`.

Main results:

* `Representable.finrank_le` — a lower bound: any `H`-head model of `f` forces
  `finrank (span (range f)) ≤ H`;
* `representable_finrank` — a matching constructive upper bound: `finrank (span (range f))`
  heads always suffice;
* `minHeads_eq_finrank` — hence the minimal head count is *exactly* the rank of the value
  table, an exact resource characterization;
* `minHeads_eq_card_of_linearIndependent` — the catalog's `|X|` heads are necessary precisely
  when the value tables are linearly independent, and
* `minHeads_le_one_of_rank_one` — a family of tasks where a single head replaces `|X|` of
  them, so the exponential head count of exact finite lookup is an artifact of worst-case
  rank, not of the architecture.
-/

open scoped BigOperators
open Submodule Set Module

open HeadComplexity

variable {X Y : Type*} [Fintype X]

theorem HeadComplexity.minHeads_le_card[DecidableEq X] (f : X → Y → ℝ) :
    minHeads f ≤ Fintype.card X := by sorry
