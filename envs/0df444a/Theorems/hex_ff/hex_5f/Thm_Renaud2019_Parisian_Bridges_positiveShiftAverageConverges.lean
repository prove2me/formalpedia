-- Prove2me | Theorems.hex_ff.hex_5f.Thm_Renaud2019_Parisian_Bridges_positiveShiftAverageConverges
-- name    : Renaud2019.Parisian.Bridges.positiveShiftAverageConverges
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:56:41.658653+00:00
-- url     : https://prove2.me/theorems/ff5ff788-2733-5e1b-99e9-095f54e0ac0c
-- title:
--   Positive shift average converges
-- statement:
--   The positive shift average converges step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.positiveShiftAverageConverges (g : ℝ → ℝ) (x : ℝ) (hg : ContinuousAt g x)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (ρ : ℕ → ℝ → ℝ)
    (hρ : ∀ n t, t ∈ Ioo (0:ℝ) (ε n) → 0 ≤ ρ n t)
    (hi : ∀ n, IntegrableOn (ρ n) (Ioo 0 (ε n)))
    (hρ₁ : ∀ n, (∫ t in Ioo (0:ℝ) (ε n), ρ n t) = 1)
    (hI : ∀ n, IntegrableOn (fun t => ρ n t*g (x+t)) (Ioo 0 (ε n))) :
    Tendsto (fun n => ∫ t in Ioo 0 (ε n), ρ n t*g (x+t)) atTop (𝓝 (g x)) := by sorry
