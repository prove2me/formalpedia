-- Prove2me | Theorems.hex_f7.hex_ff.Thm_Auto_aux_gaussianBumpDecomposition_varRho0Frequency_compactSupport
-- name    : Auto.aux_gaussianBumpDecomposition_varRho0Frequency_compactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:27.085488+00:00
-- url     : https://prove2.me/theorems/f7fff9b9-9dac-4514-aee5-f6e54621069b
-- title:
--   Auto: aux gaussian Bump Decomposition var Rho0 Frequency compact Support
-- statement:
--   Auxiliary for gaussianBumpDecomposition: the first frequency component has compact support.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14529-L14537
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14529-L14537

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

theorem Auto.aux_gaussianBumpDecomposition_varRho0Frequency_compactSupport (phiHat : ℝ → ℂ)
    {lambdaMinus : ℝ} (hlambdaMinus : 0 < lambdaMinus)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1) (muMinus nu : ℝ) :
    HasCompactSupport (fourScaleGaussianVarRho0Frequency phiHat muMinus lambdaMinus nu) := by sorry
