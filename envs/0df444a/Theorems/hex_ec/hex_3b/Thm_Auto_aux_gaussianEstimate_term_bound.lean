-- Prove2me | Theorems.hex_ec.hex_3b.Thm_Auto_aux_gaussianEstimate_term_bound
-- name    : Auto.aux_gaussianEstimate_term_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:56:53.610549+00:00
-- url     : https://prove2.me/theorems/ec3b65be-a652-536f-9e95-c50a93c65ae3
-- title:
--   Auto: aux gaussian Estimate term bound
-- statement:
--   The Auto construction uses the aux gaussian Estimate term bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10965-L10991
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10965-L10991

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

theorem Auto.aux_gaussianEstimate_term_bound (n k : ℕ) :
    (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ)) *
        (2 : ℝ) ^ (n - 2 * k) * Real.pi ^ (n - k) ≤
      (2 : ℝ) ^ (n ^ 2 + 3 * n) := by sorry
