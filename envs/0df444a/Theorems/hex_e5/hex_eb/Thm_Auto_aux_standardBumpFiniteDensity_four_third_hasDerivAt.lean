-- Prove2me | Theorems.hex_e5.hex_eb.Thm_Auto_aux_standardBumpFiniteDensity_four_third_hasDerivAt
-- name    : Auto.aux_standardBumpFiniteDensity_four_third_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:41:50.616559+00:00
-- url     : https://prove2.me/theorems/e5eb4a08-b9e8-56a9-8bb1-1e8cbcf14361
-- title:
--   Auto: aux standard Bump Finite Density four third has Deriv At
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, this gives
--   the third derivative of the fourth finite density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2656-L2673
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2656-L2673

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

theorem Auto.aux_standardBumpFiniteDensity_four_third_hasDerivAt (x : ℝ) :
    HasDerivAt (deriv (deriv (aux_standardBumpFiniteDensity 4)))
      ((deriv (deriv (aux_standardBumpFiniteDensity 3)) (x + aux_standardBumpRadius 3) -
        deriv (deriv (aux_standardBumpFiniteDensity 3)) (x - aux_standardBumpRadius 3)) /
        (2 * aux_standardBumpRadius 3)) x := by sorry
