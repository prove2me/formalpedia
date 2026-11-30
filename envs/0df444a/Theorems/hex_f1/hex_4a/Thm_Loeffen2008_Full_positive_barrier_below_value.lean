-- Prove2me | Theorems.hex_f1.hex_4a.Thm_Loeffen2008_Full_positive_barrier_below_value
-- name    : Loeffen2008.Full.positive_barrier_below_value
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:25:07.374689+00:00
-- url     : https://prove2.me/theorems/f14a8b04-3375-5cf2-a7b5-0c91e1da61f3
-- title:
--   Positive-barrier dividends at and below the barrier
-- statement:
--   For a nonmonotone spectrally negative Lévy process with the usual filtration conditions, positive discount and a continuously differentiable scale function, the discounted reflected dividend reward for positive barrier a and initial capital between zero and a equals the scale-function ratio. No finite first moment assumption is imposed.
-- source:
--   Loeffen (2008), Proposition 1, reprint pp. 4–5; https://arxiv.org/pdf/0811.1862

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.positive_barrier_below_value
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)) :
    ∀ a x : ℝ, 0 < a → 0 ≤ x → x ≤ a →
      dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x) := by sorry
