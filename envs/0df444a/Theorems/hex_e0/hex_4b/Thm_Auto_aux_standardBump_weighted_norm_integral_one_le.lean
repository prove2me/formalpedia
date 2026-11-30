-- Prove2me | Theorems.hex_e0.hex_4b.Thm_Auto_aux_standardBump_weighted_norm_integral_one_le
-- name    : Auto.aux_standardBump_weighted_norm_integral_one_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:56.874618+00:00
-- url     : https://prove2.me/theorems/e04b1698-aa63-4ff0-b97e-5e78756fee27
-- title:
--   Auto: aux standard Bump weighted norm integral one le
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this integrates the first sharp weighted
--   estimate used for the low Fourier derivative order.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3830-L3843
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3830-L3843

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

theorem Auto.aux_standardBump_weighted_norm_integral_one_le :
    ∫ x : ℝ, |x| * ‖(standardBump x : ℂ)‖ ≤ 16 := by sorry
