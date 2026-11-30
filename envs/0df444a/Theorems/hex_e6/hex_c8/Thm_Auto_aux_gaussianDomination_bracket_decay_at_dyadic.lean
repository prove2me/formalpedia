-- Prove2me | Theorems.hex_e6.hex_c8.Thm_Auto_aux_gaussianDomination_bracket_decay_at_dyadic
-- name    : Auto.aux_gaussianDomination_bracket_decay_at_dyadic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:07.714079+00:00
-- url     : https://prove2.me/theorems/e6c8c625-c0f3-468f-8dc0-1557b2760000
-- title:
--   Auto: aux gaussian Domination bracket decay at dyadic
-- statement:
--   For `Auto.gaussianDomination` and `gaussianDomination`, this
--    bounds the bracket decay
--   by the dyadic power associated with a nonzero selected index.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6526-L6542
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6526-L6542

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

theorem Auto.aux_gaussianDomination_bracket_decay_at_dyadic (N y : ℝ) (hN : 1 < N) (m : ℕ)
    (hm : 0 < m) (hlow : (2 : ℝ) ^ (m - 1) < y) :
    (1 + y) ^ (-N) ≤ Real.rpow 2 (-N * ((m : ℝ) - 1)) := by sorry
