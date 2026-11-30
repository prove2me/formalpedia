-- Prove2me | Theorems.hex_f2.hex_59.Thm_Auto_aux_standardBumpFiniteDensity_four_third_deriv_bound
-- name    : Auto.aux_standardBumpFiniteDensity_four_third_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:42:49.502973+00:00
-- url     : https://prove2.me/theorems/f259b53c-3a3f-5e23-8762-5c5cf5f9e4ec
-- title:
--   Auto: aux standard Bump Finite Density four third deriv bound
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, bound the
--   third derivative of the fourth finite density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2690-L2695
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2690-L2695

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

theorem Auto.aux_standardBumpFiniteDensity_four_third_deriv_bound (x : ℝ) :
    |deriv (deriv (deriv (aux_standardBumpFiniteDensity 4))) x| ≤ 4096 := by sorry
