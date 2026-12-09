-- Prove2me | Theorems.hex_e7.hex_55.Thm_Renaud2019_Parisian_Bridges_m4FeedbackGridActionMeasurable
-- name    : Renaud2019.Parisian.Bridges.m4FeedbackGridActionMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:45:02.217577+00:00
-- url     : https://prove2.me/theorems/e755cee8-7f2f-54b8-be48-a02095886496
-- title:
--   Feedback grid action measurable
-- statement:
--   Measurable feedback choices based on the funded pre-payment reserve give measurable actions in the increasing node histories. They also give a measurable rule on coordinate path space when the filtration is fixed to that coordinate measurable space.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Data.Real.Basic

open MeasureTheory
set_option autoImplicit false

/-- Measurable feedback choices based on the funded pre-payment reserve
give measurable actions in the increasing node histories. They also give
a measurable rule on coordinate path space when the filtration is fixed
to that coordinate measurable space. -/

theorem Renaud2019.Parisian.Bridges.m4FeedbackGridActionMeasurable {Ω : Type*} (𝓖 : ℕ → MeasurableSpace Ω) (h𝓖 : Monotone 𝓖)
    (R : ℕ → Ω → ℝ) (hR : ∀ i, Measurable[𝓖 i] (R i))
    (a : ℕ → ℝ → ℝ) (ha : ∀ i, Measurable (a i))
    (hFund : ∀ i z, 0 ≤ a i z ∧ a i z ≤ max 0 z) :
    let B : ℕ → Ω → ℝ := Nat.rec (fun _ => 0) (fun k b ω => b ω + a k (R k ω-b ω))
    let d (k : ℕ) (ω : Ω) := a k (R k ω-B k ω)
    (∀ i, Measurable[𝓖 i] (B i) ∧ Measurable[𝓖 i] (d i)) ∧
    ∀ i ω, 0 ≤ d i ω ∧ d i ω ≤ max 0 (R i ω-B i ω) := by sorry
