-- Prove2me | solution 1 for GrokkingVector.grokking_window_eq
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-17T13:16:41.260333+00:00
-- url     : https://prove2.me/submissions/727eebf3-1e9b-46e9-9b6f-948c8a6cd8c5

-- Sol generated from MachineLearning/GrokkingDelayedTransition/VectorMargin.lean
import Mathlib
import Definitions.hex_d9.hex_c4.Def_MachineLearning_GrokkingDelayedTransition_VectorMargin
import Theorems.hex_ac.hex_ec.Thm_GrokkingVector_netRamp_eq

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


theorem exNet_eq (p t : ℝ) : exNet p t = -1 + relu (t * p) := by
  simp [exNet, netRamp_eq, signal]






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





open GrokkingVector in
theorem solution:
    {t : ℝ | 0 ≤ t ∧ TrainPerfect t ∧ ¬ TestCorrect t} = Ioc (1 / 2 : ℝ) 2 := by
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_Ioc, TrainPerfect, TestCorrect, exNet_eq, relu, one_mul]
  constructor
  · rintro ⟨ht0, ⟨h1, h2⟩, h3⟩
    constructor
    · by_contra hcon
      push_neg at hcon
      have : max (t * 2) 0 ≤ 1 := by
        rcases max_cases (t * 2) (0 : ℝ) with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> linarith
      linarith
    · by_contra hcon
      push_neg at hcon
      have hmax : max (t * (1 / 2)) 0 = t * (1 / 2) := max_eq_left (by linarith)
      rw [hmax] at h3
      apply h3
      linarith
  · rintro ⟨h1, h2⟩
    have ht0 : (0 : ℝ) ≤ t := by linarith
    refine ⟨ht0, ⟨?_, ?_⟩, ?_⟩
    · have hmax : max (t * 2) 0 = t * 2 := max_eq_left (by linarith)
      rw [hmax]; linarith
    · have hmax : max (t * (-1)) 0 = 0 := max_eq_right (by nlinarith)
      rw [hmax]; linarith
    · intro hcon
      have hmax : max (t * (1 / 2)) 0 = t * (1 / 2) := max_eq_left (by linarith)
      rw [hmax] at hcon
      linarith
