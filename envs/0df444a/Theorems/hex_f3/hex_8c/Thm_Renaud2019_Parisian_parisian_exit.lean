-- Prove2me | Theorems.hex_f3.hex_8c.Thm_Renaud2019_Parisian_parisian_exit
-- name    : Renaud2019.Parisian.parisian_exit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T20:01:33.294695+00:00
-- url     : https://prove2.me/theorems/f38c0d70-7a08-52b2-bd2d-51f5dadb14d8
-- title:
--   Appendix A (A1): exit before exponential Parisian ruin
-- statement:
--   The discounted probability of an uncontrolled strict upward passage before Parisian killing is the ratio of the second scale function at the initial reserve and at the nonnegative upper boundary. The payoff on the left is defined using the actual negative occupation along the path.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Equation (A1), cited Lkabous and Renaud (2019).

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem parisian_exit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W) :
    ∀ x a : ℝ, x ≤ a → 0 ≤ a →
      killedUpValue L p q x a =
        ENNReal.ofReal (parisianScale L p q W x / parisianScale L p q W a) := by
  sorry

end Renaud2019.Parisian
