-- Prove2me | Theorems.hex_e5.hex_a3.Thm_SYK_GaussianConcentration_pi_gaussian_stein_coord
-- name    : SYK.GaussianConcentration.pi_gaussian_stein_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:58:42.313713+00:00
-- url     : https://prove2.me/theorems/e5a3d155-ba78-5c18-bdf1-f8b63f0748e6
-- title:
--   Gaussian Concentration: pi gaussian stein coord
-- statement:
--   **Tensorized Stein identity on the product Gaussian measure.**  For a `C¹` function `h`
--   on `ι → ℝ` whose value and selected coordinate derivative have exponential growth
--   `C e^{c ∑ⱼ |yⱼ|}`, integration against the product of standard Gaussians satisfies
--   `∫ yᵢ h y = ∫ ∂ᵢ h y`.  This is Fubini over the `i`-th coordinate combined with the
--   one-dimensional Stein identity `gaussianReal_stein`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L431-L513
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L431-L513

module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
open SYK SYK.GaussianConcentration

theorem SYK.GaussianConcentration.pi_gaussian_stein_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : (ι → ℝ) → ℝ) (i : ι)
    (hh : ContDiff ℝ 1 h) (C c : ℝ)
    (hhb : ∀ y, |h y| ≤ C * Real.exp (c * ∑ j, |y j|))
    (hdb : ∀ y,
      |fderiv ℝ h y (Pi.single i 1)| ≤ C * Real.exp (c * ∑ k, |y k|)) :
    ∫ y, y i * h y ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = ∫ y, fderiv ℝ h y (Pi.single i 1) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by sorry
