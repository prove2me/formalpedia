-- Prove2me | Theorems.hex_f4.hex_fd.Thm_Auto_aux_fourScaleGaussian_varRho2_rescale
-- name    : Auto.aux_fourScaleGaussian_varRho2_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:57:08.754149+00:00
-- url     : https://prove2.me/theorems/f4fd3c39-5725-59d8-b40b-d8326ce777e1
-- title:
--   Auto: aux four Scale Gaussian var Rho2 rescale
-- statement:
--   The Auto construction uses the aux four Scale Gaussian var Rho2 rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15144-L15152
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15144-L15152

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

theorem Auto.aux_fourScaleGaussian_varRho2_rescale (phiHat : ℝ → ℂ)
    (muMinus muPlus lambdaMinus lambdaPlus nu : ℝ) (hlambdaPlus : lambdaPlus ≠ 0) :
    fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu =
      FourierTransformInv.fourierInv (fun xi : ℝ => secondGaussianMultiplier phiHat
        (muMinus * Real.sqrt |nu| / lambdaPlus) (lambdaMinus / lambdaPlus)
        (Real.sqrt (muPlus ^ 2 - muMinus ^ 2) / lambdaPlus) nu (lambdaPlus * xi)) := by sorry
