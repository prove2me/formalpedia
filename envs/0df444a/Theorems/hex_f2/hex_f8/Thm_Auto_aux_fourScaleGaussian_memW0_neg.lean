-- Prove2me | Theorems.hex_f2.hex_f8.Thm_Auto_aux_fourScaleGaussian_memW0_neg
-- name    : Auto.aux_fourScaleGaussian_memW0_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:43.812452+00:00
-- url     : https://prove2.me/theorems/f2f849fc-1cea-5b71-bc2c-f55b0d3044e1
-- title:
--   Auto: aux four Scale Gaussian mem W0 neg
-- statement:
--   The Wiener norm is closed under negation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15056-L15063
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15056-L15063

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

theorem Auto.aux_fourScaleGaussian_memW0_neg (f : ℝ → ℂ) (hf : MemW0 f) :
    MemW0 (fun x => -f x) := by sorry
