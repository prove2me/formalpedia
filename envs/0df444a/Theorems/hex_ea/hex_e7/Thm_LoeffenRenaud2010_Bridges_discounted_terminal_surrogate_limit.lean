-- Prove2me | Theorems.hex_ea.hex_e7.Thm_LoeffenRenaud2010_Bridges_discounted_terminal_surrogate_limit
-- name    : LoeffenRenaud2010.Bridges.discounted_terminal_surrogate_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:51:48.741919+00:00
-- url     : https://prove2.me/theorems/eae72736-a954-5245-b074-07ec63e572ca
-- title:
--   Clipped discounted cash and integrable signed terminal rewards preserve an expectation bound
-- statement:
--   Use dominated convergence for the terminal indicator and continuity of EReal addition at a finite terminal expectation.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.discounted_terminal_surrogate_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℝ) (hZ : Integrable Z P) (A : ℕ → Set Ω)
    (hA : ∀ n, MeasurableSet (A n)) (hM : Monotone A)
    (hZ0 : ∀ w ∉ ⋃ n, A n, Z w = 0)
    (C : ℕ → ℝ≥0∞) (c : ℝ≥0∞) (hc : Tendsto C atTop (𝓝 c))
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (v : ℝ)
    (h : ∀ n, (C n : EReal) +
      (fun z : ℝ => (z : EReal)) ((∫ w, (A n).indicator Z w ∂P)-r n) ≤ v) :
    (c : EReal) + (fun z : ℝ => (z : EReal)) (∫ w, Z w ∂P) ≤ v := by
  sorry
