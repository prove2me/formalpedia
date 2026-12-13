-- Prove2me | Theorems.hex_fa.hex_55.Thm_RefractedLevy2010_Bridges_adaptedLevelAvoidance
-- name    : RefractedLevy2010.Bridges.adaptedLevelAvoidance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:23:50.207966+00:00
-- url     : https://prove2.me/theorems/fa55b80a-9f96-55a6-8952-d648fcb80387
-- title:
--   No level occupation for adapted bounded-slope corrections under small-increment nonconcentration
-- statement:
--   If threshold contact has positive product measure, its translated overlap tends back to that measure. Independent stationary increments then force shrinking bounded-slope intervals to capture probability tending to one.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.adaptedLevelAvoidance {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ)
    (hBad : ¬ Tendsto (fun h : ℝ => P {ω | |X.X h.toNNReal ω| ≤ δ*h})
      (𝓝[>] 0) (𝓝 1))
    (C : ℝ → Ω → ℝ) (hC : Measurable (Function.uncurry C))
    (hCa : ∀ t : ℝ, Measurable[𝓕 t.toNNReal] (C t))
    (hCb : ∀ ω t s, 0 ≤ t → t ≤ s → 0 ≤ C s ω-C t ω ∧ C s ω-C t ω ≤ δ*(s-t)) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      x + X.X t.toNNReal ω-C t ω ≠ b  := by sorry
