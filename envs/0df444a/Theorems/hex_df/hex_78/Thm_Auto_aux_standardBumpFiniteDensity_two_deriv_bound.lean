-- Prove2me | Theorems.hex_df.hex_78.Thm_Auto_aux_standardBumpFiniteDensity_two_deriv_bound
-- name    : Auto.aux_standardBumpFiniteDensity_two_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:42:05.208+00:00
-- url     : https://prove2.me/theorems/df78e1d9-1d53-423f-89b0-247998e9f7d4
-- title:
--   Auto: aux standard Bump Finite Density two deriv bound
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, bound the
--   first derivative of the second finite density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2414-L2419
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2414-L2419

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

theorem Auto.aux_standardBumpFiniteDensity_two_deriv_bound (x : ℝ) :
    |deriv (aux_standardBumpFiniteDensity 2) x| ≤ 8 := by sorry
