-- Prove2me | Theorems.hex_fd.hex_82.Thm_DeGiorgi_linfty_subsolution_Moser_on_ball
-- name    : DeGiorgi.linfty_subsolution_Moser_on_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:47:55.702314+00:00
-- url     : https://prove2.me/theorems/fd827c03-c683-5c0d-965e-faa5d2ed5861
-- title:
--   De Giorgi: linfty subsolution Moser on ball
-- statement:
--   Moser `L^p → L∞` estimate on an arbitrary ball, in the same a.e.-power
--   format as the unit-ball Chapter 06 theorem.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/ScaledBallEstimates.lean#L187-L287
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/ScaledBallEstimates.lean#L187-L287

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.linfty_subsolution_Moser_on_ball
    (hd : 2 < (d : ℝ))
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : NormalizedEllipticCoeff d (Metric.ball x₀ R))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsub : IsSubsolution A.1 u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ p₀) (Metric.ball x₀ R) volume) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (R / 2 : ℝ))),
      |max (u x) 0| ^ p₀ ≤
        C_Moser d * A.1.Λ ^ ((d : ℝ) / 2) *
          (p₀ / (p₀ - 1)) ^ (d : ℝ) *
          ((R ^ Module.finrank ℝ E)⁻¹ *
            ∫ x in Metric.ball x₀ R, |max (u x) 0| ^ p₀ ∂volume) := by sorry
