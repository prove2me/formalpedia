-- Prove2me | Theorems.hex_e2.hex_6a.Thm_Auto_aux_derivativeEstimateForG_descPochhammer_bound
-- name    : Auto.aux_derivativeEstimateForG_descPochhammer_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:51:42.153402+00:00
-- url     : https://prove2.me/theorems/e26a103a-f081-5c2d-bc48-70772e9c1383
-- title:
--   Auto: aux derivative Estimate For G desc Pochhammer bound
-- statement:
--   For `derivativeEstimateForG`, the falling-factorial coefficient of the positive-order
--   derivative is bounded by the corresponding factorial on `[-1, 0]`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11224-L11245
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11224-L11245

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

theorem Auto.aux_derivativeEstimateForG_descPochhammer_bound (N : ℕ) {nu : ℝ}
    (hnu : -1 ≤ nu) (hnu0 : nu ≤ 0) :
    |(descPochhammer ℝ N).eval nu| ≤ N.factorial := by sorry
