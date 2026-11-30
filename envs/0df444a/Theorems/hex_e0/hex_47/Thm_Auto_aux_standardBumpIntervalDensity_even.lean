-- Prove2me | Theorems.hex_e0.hex_47.Thm_Auto_aux_standardBumpIntervalDensity_even
-- name    : Auto.aux_standardBumpIntervalDensity_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:00.98704+00:00
-- url     : https://prove2.me/theorems/e0471230-c313-5ab0-87b3-61cb632b1498
-- title:
--   Auto: aux standard Bump Interval Density even
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierShape`, this records the symmetry of each normalized interval
--   density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2776-L2781
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2776-L2781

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

theorem Auto.aux_standardBumpIntervalDensity_even (r x : ℝ) :
    aux_standardBumpIntervalDensity r (-x) = aux_standardBumpIntervalDensity r x := by sorry
