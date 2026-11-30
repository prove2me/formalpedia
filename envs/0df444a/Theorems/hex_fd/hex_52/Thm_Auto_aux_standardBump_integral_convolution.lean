-- Prove2me | Theorems.hex_fd.hex_52.Thm_Auto_aux_standardBump_integral_convolution
-- name    : Auto.aux_standardBump_integral_convolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:44:15.739178+00:00
-- url     : https://prove2.me/theorems/fd526971-f6f6-42cc-9c9f-28fba62d03e8
-- title:
--   Auto: aux standard Bump integral convolution
-- statement:
--   For `Auto.standardBumpProperties`, this evaluates the integral
--    of a convolution of
--   integrable real densities.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1211-L1216
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1211-L1216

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

theorem Auto.aux_standardBump_integral_convolution (f g : ℝ → ℝ)
    (hf : Integrable f) (hg : Integrable g) :
    ∫ x : ℝ, (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x =
      (∫ x : ℝ, f x) * (∫ x : ℝ, g x) := by sorry
