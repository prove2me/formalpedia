-- Prove2me | Theorems.hex_f1.hex_3f.Thm_Auto_aux_standardBumpFiniteDensity_four_deriv_eq
-- name    : Auto.aux_standardBumpFiniteDensity_four_deriv_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:35.396877+00:00
-- url     : https://prove2.me/theorems/f13f51a1-9d4a-4a9e-9a6b-2e9bd693db24
-- title:
--   Auto: aux standard Bump Finite Density four deriv eq
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, the fourth
--   finite density has the indicated derivative formula.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2590-L2595
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2590-L2595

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

theorem Auto.aux_standardBumpFiniteDensity_four_deriv_eq (x : ℝ) :
    deriv (aux_standardBumpFiniteDensity 4) x =
      (aux_standardBumpFiniteDensity 3 (x + aux_standardBumpRadius 3) -
        aux_standardBumpFiniteDensity 3 (x - aux_standardBumpRadius 3)) /
        (2 * aux_standardBumpRadius 3) := by sorry
