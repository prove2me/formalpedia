-- Prove2me | Theorems.hex_2d.hex_14.Thm_GrokkingVector_grokking_ratio_unbounded
-- name    : GrokkingVector.grokking_ratio_unbounded
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-17T13:05:20.631408+00:00
-- url     : https://prove2.me/theorems/2d147aaf-2fb7-49d9-8970-f17c2a3a8289
-- title:
--   The grokking ratio is unbounded.
-- statement:
--   **The grokking ratio is unbounded.**  Fixing the training signal strength,
--   the ratio (test delay)/(train delay) can be made larger than any `R` by taking
--   the test signal weak enough — while both delays remain finite and sharp.
--
--   ```lean
--   theorem GrokkingVector.grokking_ratio_unbounded(strain : ℝ) (hstrain : 0 < strain) (R : ℝ) :
--       ∃ stest : ℝ, 0 < stest ∧
--         (∀ t ≤ 1 / strain, unitScore strain t ≤ 0) ∧
--         (∀ t, 1 / strain < t → 0 < unitScore strain t) ∧
--         (∀ t ≤ 1 / stest, unitScore stest t ≤ 0) ∧
--         (∀ t, 1 / stest < t → 0 < unitScore stest t) ∧
--         R < (1 / stest) / (1 / strain) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `MachineLearning/GrokkingDelayedTransition/VectorMargin.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/MachineLearning/GrokkingDelayedTransition/VectorMargin.lean#L723

-- Thm stub generated from MachineLearning/GrokkingDelayedTransition/VectorMargin.lean
import Mathlib
import Definitions.hex_d9.hex_c4.Def_MachineLearning_GrokkingDelayedTransition_VectorMargin

/-!
# Delayed margin positivity for vector-valued two-layer ReLU networks

The catalog file `Catalog/MachineLearning/GrokkingPhaseTransition.lean` treats a
width-one *scalar* network.  This file carries out Future Direction 1 (finite
hidden width, matrix weights, a finite test set, and a classification margin)
and Direction 3 (train/test separation).

Main results.

* `exists_sharp_threshold`: any monotone continuous signal that starts negative
  and is eventually positive has a *sharp* threshold `τ`: it is `≤ 0` on
  `(-∞, τ]` and `> 0` on `(τ, ∞)`.  The threshold is unique
  (`sharp_threshold_unique`).
* `margin_sharp_threshold`: the same holds for the *minimum* over a finite test
  set of finitely many such signals — the delayed transition survives taking a
  worst-case margin over a test set.
* `netMargin_delayed_positivity`: for a genuinely vector-valued two-layer ReLU
  network (hidden width `m`, input dimension `d`, matrix weights, negative
  output bias, a finite two-class test set) the classification margin is
  nonpositive up to an explicit delay and strictly positive afterwards.
* `grokking_window_eq`: for a concrete dataset the set of times at which the
  training set is already perfectly classified while the test point is still
  misclassified is *exactly* the interval `(1/2, 2]` — a formal train/test
  separation window.
-/

open GrokkingVector

open Finset Set

/-! ### Sharp thresholds for monotone continuous signals -/



/-! ### Worst-case margin over a finite test set -/







/-! ### Vector-valued two-layer ReLU networks -/















/-! ### Delayed positivity of the classification margin -/



/-! ### An explicit train/test separation window -/








/-! ### A concrete instance: the hypotheses are satisfiable and the delay is exact

The general theorem `netMargin_delayed_positivity` is not vacuous: here is a
two-class test set on which all of its hypotheses hold, and for which the sharp
margin threshold can be computed exactly (it equals `1`).
-/

open Example

open GrokkingVector
















/-!
# Quantitative delay bounds, convex (tropical) structure, and robustness

Second research cycle.  `VectorMargin.lean` proves that the worst-case margin of
a vector-valued two-layer ReLU network has a *sharp* delay `τ`.  Here we

* locate `τ` quantitatively: `delay_lower_bound_of_threshold` and
  `delay_upper_bound_of_threshold` sandwich the delay between `|c| / S`, where
  `S = ∑ⱼ aⱼ gⱼ` is the total signal of the point, and
  `(|c|/a_{j₀} - b_{j₀})/g_{j₀}` coming from any single active unit — so the
  delay scales like *output-bias magnitude divided by signal strength*;
* connect the delay to the *tropical / convex-geometric* picture of the catalog
  file `Catalog/Tropical/NeuralCoding/GrokPhaseTransition.lean`: the ramped
  network output is a convex piecewise-linear (tropical) function of the ramp
  parameter (`netRamp_convexOn`), hence the set of times at which the network
  still fails is always an interval (`failure_set_convex`) — the delayed
  transition can never happen twice;
* prove robustness of the delayed transition itself
  (`perturbed_delayed_transition`): a uniformly `ε`-close trajectory keeps the
  transition, with the threshold moving by at most `ε/κ` where `κ` is the growth
  rate after the threshold;
* prove that the ratio between test delay and train delay is unbounded
  (`grokking_ratio_unbounded`): weakening the test signal makes the grokking
  window arbitrarily long compared with the time to fit the training set.
-/

open GrokkingVector

open Finset Set

/-! ### Convexity: the tropical structure of the ramped output -/






/-! ### Quantitative bounds on the delay -/





/-! ### Robustness of the delayed transition -/


/-! ### The grokking ratio can be made arbitrarily large -/

theorem GrokkingVector.grokking_ratio_unbounded(strain : ℝ) (hstrain : 0 < strain) (R : ℝ) :
    ∃ stest : ℝ, 0 < stest ∧
      (∀ t ≤ 1 / strain, unitScore strain t ≤ 0) ∧
      (∀ t, 1 / strain < t → 0 < unitScore strain t) ∧
      (∀ t ≤ 1 / stest, unitScore stest t ≤ 0) ∧
      (∀ t, 1 / stest < t → 0 < unitScore stest t) ∧
      R < (1 / stest) / (1 / strain) := by sorry
