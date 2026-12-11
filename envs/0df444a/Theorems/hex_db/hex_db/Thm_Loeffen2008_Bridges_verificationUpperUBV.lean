-- Prove2me | Theorems.hex_db.hex_db.Thm_Loeffen2008_Bridges_verificationUpperUBV
-- name    : Loeffen2008.Bridges.verificationUpperUBV
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:17:23.618708+00:00
-- url     : https://prove2.me/theorems/dbdb7742-46e2-5eb7-8872-56567662b1f5
-- title:
--   Loeffen verification: unbounded variation dividend upper bound
-- statement:
--   For a spectrally negative Lévy process of unbounded variation, a nonnegative-at-zero HJB supersolution of the source regularity bounds the discounted dividend reward from above for each admissible dividend strategy and nonnegative initial reserve.
-- source:
--   Loeffen (2008), Lemma 4; https://arxiv.org/abs/0811.1862

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Bridges.verificationUpperUBV {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (v : ℝ → ℝ) (hv0 : 0 ≤ v 0)
    (hzero : ∀ x < (0 : ℝ), v x = 0)
    (hcont : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 2 v (Ioi 0))
    (hHJB : ∀ x > (0 : ℝ), X.GeneratorIntegrable v x ∧
      max (X.generator v x - q * v x) (1 - deriv v x) ≤ 0)
    (x : ℝ) (hx : 0 ≤ x) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsAdmissible X x D) :
    dividendValue X q x D ≤ ENNReal.ofReal (v x) := by sorry
