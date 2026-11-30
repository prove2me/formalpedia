-- Prove2me | Theorems.hex_e6.hex_2e.Thm_Auto_aux_gaussianBumpDecomposition_rhoFrequency_compactSupport
-- name    : Auto.aux_gaussianBumpDecomposition_rhoFrequency_compactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:04:32.008756+00:00
-- url     : https://prove2.me/theorems/e62ebd90-e75e-5037-8cd8-b5cc62f159b3
-- title:
--   Auto: aux gaussian Bump Decomposition rho Frequency compact Support
-- statement:
--   Auxiliary for gaussianBumpDecomposition: the defining frequency multiplier has compact
--   support.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14515-L14526
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14515-L14526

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

theorem Auto.aux_gaussianBumpDecomposition_rhoFrequency_compactSupport (phiHat : ℝ → ℂ)
    {lambdaMinus lambdaPlus : ℝ} (hlambdaMinus : 0 < lambdaMinus)
    (hlambdaPlus : 0 < lambdaPlus) (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (muMinus muPlus nu : ℝ) :
    HasCompactSupport
      (fourScaleGaussianRhoFrequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu) := by sorry
