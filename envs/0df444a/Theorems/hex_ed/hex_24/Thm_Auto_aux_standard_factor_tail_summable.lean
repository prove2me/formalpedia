-- Prove2me | Theorems.hex_ed.hex_24.Thm_Auto_aux_standard_factor_tail_summable
-- name    : Auto.aux_standard_factor_tail_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:40.32014+00:00
-- url     : https://prove2.me/theorems/ed24dcff-a127-4819-b507-22aebfe272db
-- title:
--   Auto: aux standard factor tail summable
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   records summability of the geometric majorant for the sinc-product tail.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L542-L545
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L542-L545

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

theorem Auto.aux_standard_factor_tail_summable (R : ℝ) :
    Summable (fun i : ℕ => ((Real.pi / 4) * R) ^ 2 * ((1 / 4 : ℝ) ^ i)) := by sorry
