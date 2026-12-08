-- Prove2me | Theorems.hex_fc.hex_31.Thm_LoeffenRenaud2010_Bridges_actual_primitive_residual_laplace
-- name    : LoeffenRenaud2010.Bridges.actual_primitive_residual_laplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:29:13.466065+00:00
-- url     : https://prove2.me/theorems/fc31737c-08bf-506d-936c-9543ffdcc46d
-- title:
--   The first scale primitive has the exact residual Laplace transform
-- statement:
--   Compute the diffusion, drift, jump and discount transforms using the actual scale function and recover the transform of the constant one.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_primitive_residual_laplace {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hC : ContDiffOn ℝ 1 W (Ioi 0)) (hσ0 : X.σ^2*W 0 = 0)
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))]
    (θ : ℝ) (hθ : 0 < θ) (hqθ : q < X.ψ θ) :
    let I := LoeffenRenaud2010.integratedScale W
    IntegrableOn (fun t => Real.exp (-(θ*t))*(X.generator I t-q*I t)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-(θ*t))*(X.generator I t-q*I t)) = 1/θ := by
  sorry
