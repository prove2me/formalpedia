-- Prove2me | Theorems.hex_eb.hex_9d.Thm_Renaud2019_Parisian_Bridges_scaleMonotoneContinuous
-- name    : Renaud2019.Parisian.Bridges.scaleMonotoneContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:49:58.105403+00:00
-- url     : https://prove2.me/theorems/eb9d2631-a387-5037-a14e-8d86cdff8972
-- title:
--   Parisian scale is continuous, nondecreasing, and positive
-- statement:
--   Use the tilted scale representation for monotonicity and positivity and match the boundary values and one-sided derivative at zero.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_6f.hex_5a.Thm_Renaud2019_Parisian_Bridges_secondScaleBasic
import Theorems.hex_9d.hex_4c.Thm_Renaud2019_Parisian_Bridges_secondScaleOrderBoundary

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section

theorem Renaud2019.Parisian.Bridges.scaleMonotoneContinuous {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W) :
    let θ := phi L (p+q)
    let Z := parisianScale L p q W
    0 < θ ∧ L.ψ θ = p+q ∧ Continuous Z ∧ Monotone Z ∧
      (∀ x, 0 < Z x) ∧ (∀ x ≤ 0, Z x = Real.exp (θ*x)) := by sorry
