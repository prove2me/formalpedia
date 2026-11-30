-- Prove2me | Theorems.hex_ef.hex_7a.Thm_Auto_aux_faaDiBruno_zero_cancellation
-- name    : Auto.aux_faaDiBruno_zero_cancellation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:52:09.087083+00:00
-- url     : https://prove2.me/theorems/ef7afbe4-42bc-4ce3-a4b0-bc4c0192e190
-- title:
--   Auto: aux faa Di Bruno zero cancellation
-- statement:
--   The Auto construction uses the aux faa Di Bruno zero cancellation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11597-L11635
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11597-L11635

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

theorem Auto.aux_faaDiBruno_zero_cancellation {nu z : ℝ}
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (hz : z ∈ Set.Icc (0 : ℝ) (Real.exp (-3 * Real.pi / 16))) :
    |(1 - z) ^ nu - 1| ≤ C_derivativeEstimateForG 0 * z := by sorry
