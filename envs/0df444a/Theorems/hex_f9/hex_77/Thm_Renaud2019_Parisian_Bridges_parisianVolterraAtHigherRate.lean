-- Prove2me | Theorems.hex_f9.hex_77.Thm_Renaud2019_Parisian_Bridges_parisianVolterraAtHigherRate
-- name    : Renaud2019.Parisian.Bridges.parisianVolterraAtHigherRate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:49:12.647517+00:00
-- url     : https://prove2.me/theorems/f97755be-c3bf-5f87-9da5-5c242469c6fa
-- title:
--   Parisian Volterra equation at the higher rate
-- statement:
--   Compute both one-sided Laplace transforms. The higher-rate multiplier cancels the Parisian correction, and signed Laplace uniqueness gives equality.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_e5.hex_43.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_integrable
import Theorems.hex_54.hex_73.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_product
import Theorems.hex_90.hex_60.Thm_AvramDividend_Classical_positive_causal_convolution_continuous_of_weighted_integrable
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem Renaud2019.Parisian.Bridges.parisianVolterraAtHigherRate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (hp : 0 < p)
    (W W' : ℝ → ℝ) (hW : IsScaleFunction L q W) (hW' : IsScaleFunction L (p+q) W')
    (hθ : 0 ≤ phi L (p+q)) (hroot : L.ψ (phi L (p+q)) = p+q)
    (hdom : ∀ s > phi L (p+q), p+q < L.ψ s)
    (hZc : ContinuousOn (parisianScale L p q W) (Ici 0)) :
    ∀ x ≥ 0, parisianScale L p q W x +
      p*(∫ y in Ioc (0 : ℝ) x, W' y * parisianScale L p q W (x-y))
        = Real.exp (phi L (p+q)*x) := by sorry
