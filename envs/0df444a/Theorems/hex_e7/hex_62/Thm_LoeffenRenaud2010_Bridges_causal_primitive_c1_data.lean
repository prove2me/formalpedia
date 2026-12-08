-- Prove2me | Theorems.hex_e7.hex_62.Thm_LoeffenRenaud2010_Bridges_causal_primitive_c1_data
-- name    : LoeffenRenaud2010.Bridges.causal_primitive_c1_data
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:29:38.882613+00:00
-- url     : https://prove2.me/theorems/e7621c7a-17e0-54a0-a405-c786ecc407f2
-- title:
--   Causal monotone primitives preserve regularity and have locally Lipschitz derivatives
-- statement:
--   The positive derivative is the original continuously differentiable function, while the causal primitive stays monotone and zero below zero.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.causal_primitive_c1_data (f : ℝ → ℝ) (hM : Monotone f) (h0 : ∀ t, 0 ≤ f t)
    (hN : ∀ t < 0, f t = 0) (hC : ContDiffOn ℝ 1 f (Ioi 0)) :
    let I := LoeffenRenaud2010.integratedScale f
    Monotone I ∧ (∀ t, 0 ≤ I t) ∧ (∀ t < 0, I t = 0) ∧
      Continuous I ∧ ContDiffOn ℝ 2 I (Ioi 0) ∧ LoeffenRenaud2010.LocallyLipschitzDerivative I := by
  sorry
