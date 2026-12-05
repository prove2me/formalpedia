-- Prove2me | Theorems.hex_e0.hex_7d.Thm_Kyprianou_Ch08_StageB_orderedKilledOccupationConvergence
-- name    : Kyprianou.Ch08.StageB.orderedKilledOccupationConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:55:25.710296+00:00
-- url     : https://prove2.me/theorems/e07d2dd4-06e5-57d2-8bc9-f299d9ebfaa3
-- title:
--   Descending killed occupation at nested reserve barriers
-- statement:
--   Nested upper approximations of reserves and clocks give decreasing killed upper-reserve occupations and the exact limit for every closed level test.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

/-- For nested upper approximations of the reserve and killing clock, the
closed upper-reserve occupation decreases exactly to the killed occupation.
The only possible failure is a point on the graph of the killing clock, which
has zero product measure because the time measure has no atoms. -/

theorem Kyprianou.Ch08.StageB.orderedKilledOccupationConvergence {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (μ : Measure ℝ≥0) [SFinite μ] [NullSingletonClass μ]
    (k : ℝ≥0 → ℝ≥0∞) (hk : Measurable k) (l : ℝ)
    (τ : Ω → WithTop ℝ≥0) (τn : ℕ → Ω → WithTop ℝ≥0)
    (hτ : Measurable τ) (hτn : ∀ n, Measurable (τn n))
    (V : ℝ≥0 × Ω → ℝ) (Vn : ℕ → ℝ≥0 × Ω → ℝ)
    (hVn : ∀ n, Measurable (Vn n))
    (hpath : ∀ᵐ p ∂(μ.prod P),
      Antitone (fun n => τn n p.2) ∧ (∀ n, τ p.2 ≤ τn n p.2) ∧
      Tendsto (fun n => τn n p.2) atTop (𝓝 (τ p.2)) ∧
      Antitone (fun n => Vn n p) ∧ (∀ n, V p ≤ Vn n p) ∧
      Tendsto (fun n => Vn n p) atTop (𝓝 (V p))) :
    let G (s : Ω → WithTop ℝ≥0) (R : ℝ≥0 × Ω → ℝ) : ℝ≥0∞ :=
      ∫⁻ p, if (p.1 : WithTop ℝ≥0) < s p.2 ∧ l ≤ R p then k p.1 else 0 ∂(μ.prod P)
    (∀ n : ℕ, G (τn n) (Vn n) < ⊤) →
    G τ V = ⨅ n : ℕ, G (τn n) (Vn n) := by sorry
