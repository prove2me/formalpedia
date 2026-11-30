-- Prove2me | Theorems.hex_e7.hex_89.Thm_Auto_aux_C_meanValueBumpEstimate_le
-- name    : Auto.aux_C_meanValueBumpEstimate_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:44:09.756105+00:00
-- url     : https://prove2.me/theorems/e789c395-21c3-5dbe-96b5-a7a2ccd9ca0b
-- title:
--   Auto: aux C mean Value Bump Estimate le
-- statement:
--   The sharp pass-8 mean-value constant is bounded by the former conservative fallback.
--   This is retained for downstream explicit-constant estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4718-L4751
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4718-L4751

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

theorem Auto.aux_C_meanValueBumpEstimate_le (N : ℕ) :
    C_meanValueBumpEstimate N ≤ (2 : ℝ) ^ (2 * N + 1) := by sorry
