-- Prove2me | Theorems.hex_f4.hex_f8.Thm_DeGiorgi_SmoothApproximationInternal_shellFormula_error_bound_at
-- name    : DeGiorgi.SmoothApproximationInternal.shellFormula_error_bound_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:42.87018+00:00
-- url     : https://prove2.me/theorems/f4f86fa9-4c17-534d-afc1-03a81058a7c6
-- title:
--   Smooth Approximation Internal: shell Formula error bound at
-- statement:
--   The Smooth Approximation Internal construction uses the shell Formula error bound at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L1040-L1069
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L1040-L1069

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
set_option maxHeartbeats 1600000
omit [NeZero d]

theorem DeGiorgi.SmoothApproximationInternal.shellFormula_error_bound_at
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hC : ∀ x ∈ sphereTwoControl (d := d),
      ‖fderiv ℝ (unitBallShellFormula (d := d) ψ) x‖ ≤ C)
    {n : ℕ} {x : E} (hx : x ∈ unitBallBadAnnulusTwo (d := d) (unitBallApproxEps n)) :
    ‖unitBallShellFormula (d := d) ψ x‖ ≤ C * unitBallApproxEps n := by sorry
