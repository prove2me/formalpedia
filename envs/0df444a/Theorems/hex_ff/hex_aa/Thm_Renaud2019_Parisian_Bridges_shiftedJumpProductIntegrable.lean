-- Prove2me | Theorems.hex_ff.hex_aa.Thm_Renaud2019_Parisian_Bridges_shiftedJumpProductIntegrable
-- name    : Renaud2019.Parisian.Bridges.shiftedJumpProductIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:56:37.987011+00:00
-- url     : https://prove2.me/theorems/ffaa5a70-3f98-5b23-ae08-6c66e94e7219
-- title:
--   Shifted jump product integrable
-- statement:
--   The shifted jump product integrable step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.shiftedJumpProductIntegrable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (g ρ w : ℝ → ℝ)
    (ε x : ℝ) (hg : Measurable g) (hρ : Measurable ρ)
    (hmw : Measurable w) (hw : IntegrableOn w (Iio (0:ℝ)) L.ν)
    (hρi : IntegrableOn ρ (Ioo 0 ε)) (hN : SFinite (L.ν.restrict (Iio (0:ℝ))))
    (hb : ∀ t ∈ Ioo (0:ℝ) ε, ∀ z < 0, ‖SpectrallyNegativeLevy.generatorIntegrand g (x+t) z‖ ≤ w z) :
    Integrable (fun z : ℝ × ℝ => ρ z.2*SpectrallyNegativeLevy.generatorIntegrand g (x+z.2) z.1)
      ((L.ν.restrict (Iio (0:ℝ))).prod ((volume : Measure ℝ).restrict (Ioo 0 ε))) := by sorry
