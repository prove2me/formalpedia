-- Prove2me | Theorems.hex_98.hex_6f.Thm_GrokkingTraining_crossTime_diverges_at_criticality
-- name    : GrokkingTraining.crossTime_diverges_at_criticality
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T19:33:21.594989+00:00
-- url     : https://prove2.me/theorems/986f41a4-4438-498a-9abf-cb02d7484c01
-- title:
--   The grokking delay diverges at the critical weight decay.
-- statement:
--   **The grokking delay diverges at the critical weight decay.**  For any target
--   time `T` there is a subcritical weight-decay strength whose crossing time
--   exceeds `T`; equivalently, the delay is unbounded as `λ ↑ λ_c`.
--
--   ```lean
--   theorem GrokkingTraining.crossTime_diverges_at_criticality(s theta w0 : ℝ) (hth : 0 < theta)
--       (hw0 : w0 < theta) (hs : 0 < s) (T : ℝ) :
--       ∃ lam : ℝ, 0 < lam ∧ lam < criticalDecay s theta ∧
--         T < crossTime lam s w0 theta := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `MachineLearning/GrokkingDelayedTransition/GradientFlowThreshold.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/MachineLearning/GrokkingDelayedTransition/GradientFlowThreshold.lean#L243

-- Thm stub generated from MachineLearning/GrokkingDelayedTransition/GradientFlowThreshold.lean
import Mathlib
import Definitions.hex_0f.hex_7f.Def_MachineLearning_GrokkingDelayedTransition_GradientFlowThreshold

/-!
# Deriving the grokking delay from weight-decayed training dynamics

In `Catalog/MachineLearning/GrokkingPhaseTransition.lean` the delay of the
two-layer ReLU network is *prescribed*: the bias is `-delay` by fiat.  This file
carries out Future Direction 2 (training dynamics) and part of Direction 6
(connection theorem): the delay is *derived* as the crossing time of a
weight-decayed gradient flow / gradient descent, and the bifurcation parameter of
the saddle-node normal form becomes an explicit function of the weight-decay
strength.

Main results.

* `wdFlow_hasDerivAt`, `wdFlow_isGradientFlow`, `wdFlow_init`: the explicit
  trajectory `w(t) = s/λ + (w₀ - s/λ) e^{-λ t}` is *the* gradient flow of the
  weight-decayed loss `λ w²/2 - s w`.
* `wdFlow_strictMono`, `wdFlow_lt_limit`: the trained weight increases strictly
  towards, but never reaches, the regularized optimum `s/λ`.
* `wdFlow_gt_threshold_iff`: the trajectory exceeds a fixed activation threshold
  `θ` *exactly* after the explicit time `crossTime = λ⁻¹ log((s/λ-w₀)/(s/λ-θ))`.
* `trained_relu_delayed_transition`: consequently the trained ReLU unit outputs
  exactly `0` up to `crossTime` and is strictly positive afterwards — the
  catalog's delayed transition, now with a *derived* delay.
* `crossing_exists_iff_subcritical_decay`: the threshold is crossed at all iff
  the weight decay is subcritical, `λ < λ_c := s/θ`, i.e. iff the saddle-node
  parameter `bifParam := s/λ - θ` is positive.  This is the promised connection
  between the optimization/regularization parameter and the normal form.
* `crossTime_diverges_at_criticality`: the delay is unbounded as the weight decay
  approaches its critical value — the grokking time diverges at the bifurcation.
* `gdSeq_closed_form`, `gd_delay_lower_bound`: the discrete weight-decayed
  gradient-descent iteration has the analogous closed form, and the number of
  steps before the threshold is crossed grows like `log(1/gap)`.
-/

open GrokkingTraining

open Real

/-! ### The weight-decayed loss and its gradient flow -/







/-! ### Monotone approach to the regularized optimum -/


/-! ### The crossing time: an explicit, derived delay -/





/-! ### The weight decay as bifurcation parameter -/





/-! ### Divergence of the delay at criticality -/

theorem GrokkingTraining.crossTime_diverges_at_criticality(s theta w0 : ℝ) (hth : 0 < theta)
    (hw0 : w0 < theta) (hs : 0 < s) (T : ℝ) :
    ∃ lam : ℝ, 0 < lam ∧ lam < criticalDecay s theta ∧
      T < crossTime lam s w0 theta := by sorry
