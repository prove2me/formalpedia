-- Prove2me | Theorems.hex_ff.hex_ad.Thm_Loeffen2008_Bridges_finiteHorizonDividendMajorant
-- name    : Loeffen2008.Bridges.finiteHorizonDividendMajorant
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:57:28.035844+00:00
-- url     : https://prove2.me/theorems/ffadf3b1-2b56-54cb-b835-4e8cf1e5e8bb
-- title:
--   Finite-horizon arbitrarily accurate dividend verification
-- statement:
--   For a candidate satisfying the generator and dividend gradient inequalities, a compact test controls each shifted finite grid. This produces a measurable majorant for the bounded-horizon payoff with a vanishing controllable error.
-- source:
--   Loeffen (2008), Lemma 4; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false
universe u

theorem Loeffen2008.Bridges.finiteHorizonDividendMajorant {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous]
    (q x δ ε : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε < 1)
    (T : ℝ≥0) (hT : 0 < T) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D)
    (v : ℝ → ℝ) (hv0 : 0 ≤ v 0) (hvnegative : ∀ t < 0, v t = 0)
    (hc : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 1 v (Ioi 0) ∧ (¬ X.BoundedVariation → ContDiffOn ℝ 2 v (Ioi 0)))
    (hSup : ∀ t > 0, (X.GeneratorIntegrable v t ∧ X.generator v t ≤ q*v t) ∧ 1 ≤ deriv v t) :
    let α := ENNReal.ofReal (1-ε)
    ∃ U : Ω → ℝ≥0∞, Measurable U ∧
      (∀ ω, α*ENNReal.ofReal (rightLimit D 0 ω) +
        α*(∫⁻ s in {s | 0<s ∧ s ≤ (T:ℝ) ∧ ENNReal.ofReal s < ruinTime X x D ω},
          ENNReal.ofReal (Real.exp (-(q*s))) ∂(dividendMeasure D ω)) ≤ U ω) ∧
      (∫⁻ ω, U ω ∂P) ≤ ENNReal.ofReal (v (x+δ)+ε)+ENNReal.ofReal ((T:ℝ)*(ε+ε)) := by sorry
