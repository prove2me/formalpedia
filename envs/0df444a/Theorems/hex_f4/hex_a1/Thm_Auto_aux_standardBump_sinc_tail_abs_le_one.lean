-- Prove2me | Theorems.hex_f4.hex_a1.Thm_Auto_aux_standardBump_sinc_tail_abs_le_one
-- name    : Auto.aux_standardBump_sinc_tail_abs_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:14.608483+00:00
-- url     : https://prove2.me/theorems/f4a1513b-2754-47c3-92fd-e26b432febf0
-- title:
--   Auto: aux standard Bump sinc tail abs le one
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, the
--   remaining finite sinc factors have product of absolute value at most one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1777-L1785
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1777-L1785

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

theorem Auto.aux_standardBump_sinc_tail_abs_le_one (n : ℕ) (x : ℝ) :
    |∏ i ∈ Finset.range n,
      Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ (i + 1))| ≤ 1 := by sorry
