-- Prove2me | Theorems.hex_fc.hex_d5.Thm_RefractedLevy2010_Bridges_negativeCompensatedPoissonIntegralPathwise
-- name    : RefractedLevy2010.Bridges.negativeCompensatedPoissonIntegralPathwise
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:30:53.613693+00:00
-- url     : https://prove2.me/theorems/fcd5745f-d708-5963-88a8-8b4e9512798c
-- title:
--   The compensated Poisson series equals actual raw integral minus its intensity mean
-- statement:
--   The compensated Poisson series equals actual raw integral minus its intensity mean.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Definitions.hex_5b.hex_2a.Def_LeanLevy_RandomMeasure_PoissonCompensated

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.negativeCompensatedPoissonIntegralPathwise {Ω E : Type} [MeasurableSpace E] [Nonempty E]
    (K : ℕ → Ω → ℕ) (X : ℕ → ℕ → Ω → E) (ω : Ω)
    (μ : Measure E) [SigmaFinite μ] (f : E → ℝ)
    (hm : Measurable f) (hn : ∀ z, f z ≤ 0) (hi : Integrable f μ)
    (hI : Integrable f (poissonRandomMeasure K X ω)) :
    compensatedPoissonSum K X f μ ω =
      (∫ z,f z ∂poissonRandomMeasure K X ω)-∫ z,f z ∂μ  := by sorry
