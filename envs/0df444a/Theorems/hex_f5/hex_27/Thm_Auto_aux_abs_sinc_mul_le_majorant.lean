-- Prove2me | Theorems.hex_f5.hex_27.Thm_Auto_aux_abs_sinc_mul_le_majorant
-- name    : Auto.aux_abs_sinc_mul_le_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:41:24.471791+00:00
-- url     : https://prove2.me/theorems/f52704e2-c36b-5c97-99e2-90eedf57d1ba
-- title:
--   Auto: aux abs sinc mul le majorant
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   turns the boundedness and inverse decay of a sinc factor into a globally integrable-type
--   majorant after multiplication by a positive scale.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1702-L1731
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1702-L1731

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

theorem Auto.aux_abs_sinc_mul_le_majorant {a c : ℝ} (ha : 0 < a) (hc : 2 ≤ c)
    (hca : 2 ≤ c * a) (x : ℝ) :
    |Real.sinc (a * x)| ≤ c * (1 + |x|)⁻¹ := by sorry
