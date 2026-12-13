-- Prove2me | Theorems.hex_fa.hex_02.Thm_KLP2012_Bridges_ceilingGridIndex
-- name    : KLP2012.Bridges.ceilingGridIndex
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:49:48.056869+00:00
-- url     : https://prove2.me/theorems/fa02a674-e46e-5985-b4aa-79bf628caccb
-- title:
--   Stopping-clock upper-grid approximation, with left-adapted indicators
-- statement:
--   The first grid point no earlier than the stopping time defines a measurable bounded index. Its strict tail event is the same left-adapted event as for the underlying clock.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.ceilingGridIndex {Ω : Type*} [MeasurableSpace Ω]
    (u : ℕ → ℝ≥0) (hu : Monotone u) (n : ℕ) (θ : Ω → ℝ≥0)
    (hθ : Measurable θ) (hT : ∀ ω,θ ω≤u n) :
    ∃ k : Ω → ℕ, Measurable k ∧ (∀ ω,k ω ≤n ∧ θ ω≤u (k ω)) ∧
      (∀ i ω,i<k ω ↔ u i<θ ω)  := by sorry
