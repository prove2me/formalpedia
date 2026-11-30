-- Prove2me | Theorems.hex_f8.hex_b8.Thm_Auto_aux_twoBump_constant_bound
-- name    : Auto.aux_twoBump_constant_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:33.260384+00:00
-- url     : https://prove2.me/theorems/f8b8dd58-3ae9-4475-8044-d198826a4fe8
-- title:
--   Auto: aux two Bump constant bound
-- statement:
--   For source label `Auto.twoBumpEstimate` and public theorem
--    `twoBumpEstimate`, this
--   compares the integrated pointwise constant with `C_twoBumpEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6957-L6969
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6957-L6969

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

theorem Auto.aux_twoBump_constant_bound (n : ℝ) (hn : 1 < n) :
    (2 : ℝ) ^ (n - 1) * (4 / (n - 1)) ≤
      2 ^ (1 + n) * (1 + (n - 1)⁻¹) := by sorry
