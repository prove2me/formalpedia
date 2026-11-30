-- Prove2me | Theorems.hex_fe.hex_6a.Thm_Auto_aux_standardBumpFiniteDensity_four_contDiff
-- name    : Auto.aux_standardBumpFiniteDensity_four_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:15.491133+00:00
-- url     : https://prove2.me/theorems/fe6a141b-ce71-57ff-a79d-aac55ad5dbdc
-- title:
--   Auto: aux standard Bump Finite Density four cont Diff
-- statement:
--   For `existsUniversalPair`, the fourth finite density is three times continuously
--   differentiable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2737-L2756
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2737-L2756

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

theorem Auto.aux_standardBumpFiniteDensity_four_contDiff :
    ContDiff ℝ 3 (aux_standardBumpFiniteDensity 4) := by sorry
