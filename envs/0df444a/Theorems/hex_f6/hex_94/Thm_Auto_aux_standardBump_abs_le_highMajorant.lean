-- Prove2me | Theorems.hex_f6.hex_94.Thm_Auto_aux_standardBump_abs_le_highMajorant
-- name    : Auto.aux_standardBump_abs_le_highMajorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:13:30.722142+00:00
-- url     : https://prove2.me/theorems/f694b0f6-bef9-5ac3-b04a-89a4bb8f39fe
-- title:
--   Auto: aux standard Bump abs le high Majorant
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   passes the arbitrary finite-product majorant to the standard-bump limit.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2011-L2019
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2011-L2019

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

theorem Auto.aux_standardBump_abs_le_highMajorant (r : ℕ) (x : ℝ) :
    |standardBump x| ≤
      3 * (2 : ℝ) ^ (r * (r - 1) / 2 + 2 * r) * (1 + |x|)⁻¹ ^ (r + 1) := by sorry
