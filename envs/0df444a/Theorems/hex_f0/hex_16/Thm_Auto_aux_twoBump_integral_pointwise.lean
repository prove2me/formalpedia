-- Prove2me | Theorems.hex_f0.hex_16.Thm_Auto_aux_twoBump_integral_pointwise
-- name    : Auto.aux_twoBump_integral_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:25.410277+00:00
-- url     : https://prove2.me/theorems/f016d79f-03c9-4996-91be-f44843e65a69
-- title:
--   Auto: aux two Bump integral pointwise
-- statement:
--   For source label `Auto.twoBumpEstimate` and public theorem
--    `twoBumpEstimate`, this
--   integrates a nonnegative pointwise majorization.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6939-L6950
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6939-L6950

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

theorem Auto.aux_twoBump_integral_pointwise {f g h : ℝ → ℝ} {K w : ℝ}
    (hg : Integrable g) (hh : Integrable h) (hfn : ∀ x, 0 ≤ f x)
    (hpoint : ∀ x, f x ≤ K * w * (g x + h x)) :
    ∫ x : ℝ, f x ≤ K * w * ((∫ x : ℝ, g x) + ∫ x : ℝ, h x) := by sorry
