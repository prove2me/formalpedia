-- Prove2me | Theorems.hex_fb.hex_c4.Thm_Auto_aux_standardBumpRadiusSum_nonneg
-- name    : Auto.aux_standardBumpRadiusSum_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:48.901857+00:00
-- url     : https://prove2.me/theorems/fbc4e03a-9c2f-4a76-8ef9-192b4c1dfa77
-- title:
--   Auto: aux standard Bump Radius Sum nonneg
-- statement:
--   For `Auto.standardBumpProperties`, finite sums of the short
--    interval radii are nonnegative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L708-L709
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L708-L709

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

theorem Auto.aux_standardBumpRadiusSum_nonneg (n : ℕ) : 0 ≤ aux_standardBumpRadiusSum n := by sorry
