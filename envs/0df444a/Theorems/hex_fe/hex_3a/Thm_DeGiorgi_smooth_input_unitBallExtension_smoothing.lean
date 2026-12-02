-- Prove2me | Theorems.hex_fe.hex_3a.Thm_DeGiorgi_smooth_input_unitBallExtension_smoothing
-- name    : DeGiorgi.smooth_input_unitBallExtension_smoothing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:14:54.838268+00:00
-- url     : https://prove2.me/theorems/fe3ad642-2279-5d8a-9f87-7ca71af7aaf2
-- title:
--   De Giorgi: smooth input unit Ball Extension smoothing
-- statement:
--   Smooth-input interface smoothing for the explicit extension operator.
--
--   For smooth compactly supported input `ψ`, the piecewise extension
--   `unitBallExtension ψ` can itself be approximated globally in full `W^{1,p}` by
--   smooth compactly supported functions. The gradient side is expressed against
--   some global field `Gψ` attached to the exact extension.
--
--   The surrounding rough-data extension theorem follows from this together with the
--   already available unit-ball approximation theorem.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothApproximation.lean#L1242-L1362
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothApproximation.lean#L1242-L1362

import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Definitions.hex_e5.hex_f1.Def_DeGiorgi_BallExtension_SmoothApproximation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open SmoothApproximationInternal

theorem DeGiorgi.smooth_input_unitBallExtension_smoothing
    {p : ℝ} (hp : 1 < p) {ψ : E → ℝ}
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (_hψ_cpt : HasCompactSupport ψ) :
    ∃ Gψ : E → E,
      MemLp (unitBallExtension (d := d) ψ) (ENNReal.ofReal p) volume ∧
      (∀ i : Fin d, MemLp (fun x => Gψ x i) (ENNReal.ofReal p) volume) ∧
      (∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) ψ x|) ^ p ∂volume)
        ≤ C_unitBallExtensionFun d *
          ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |ψ x|) ^ p ∂volume ∧
      (∫⁻ x, (ENNReal.ofReal ‖Gψ x‖) ^ p ∂volume)
        ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ ψ x‖) ^ p ∂volume) +
          C_unitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |ψ x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ ψ x‖) ^ p ∂volume) ∧
      ∃ Φ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (Φ n)) ∧
        (∀ n, HasCompactSupport (Φ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => Φ n x - unitBallExtension (d := d) ψ x)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0) ∧
        ∀ i : Fin d,
          Tendsto
            (fun n =>
              eLpNorm
                (fun x => (fderiv ℝ (Φ n) x) (EuclideanSpace.single i 1) - Gψ x i)
                (ENNReal.ofReal p) volume)
            atTop (nhds 0) := by sorry
