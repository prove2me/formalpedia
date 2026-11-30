-- Prove2me | Theorems.hex_fa.hex_de.Thm_Auto_aux_fourScaleGaussian_gaussian_component_rescale
-- name    : Auto.aux_fourScaleGaussian_gaussian_component_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:17.001165+00:00
-- url     : https://prove2.me/theorems/fadea814-5c4e-46bd-a970-0c9d9179cc60
-- title:
--   Auto: aux four Scale Gaussian gaussian component rescale
-- statement:
--   Estimate a rescaled Gaussian-bump component.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15258-L15324
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15258-L15324

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_fourScaleGaussian_gaussian_component_rescale (c : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (phiHat : ℝ → ℂ) (hc : 0 < c) (beta a : ℝ) (hbeta : 0 ≤ beta)
    (hbetaOne : beta ≤ 1) (ha : 0 < a) (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c) :
    MemW0 (FourierTransformInv.fourierInv
      (fun xi : ℝ => gaussianBumpQuotient beta phiHat (a * xi))) ∧
      ∀ x : ℝ, ‖FourierTransformInv.fourierInv
        (fun xi : ℝ => gaussianBumpQuotient beta phiHat (a * xi)) x‖ ≤
        c * (2 * C_smoothDecay2 N *
          max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate N)) *
          scaledBracketBump N a x := by sorry
