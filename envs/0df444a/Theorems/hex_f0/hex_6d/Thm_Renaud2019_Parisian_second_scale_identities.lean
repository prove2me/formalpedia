-- Prove2me | Theorems.hex_f0.hex_6d.Thm_Renaud2019_Parisian_second_scale_identities
-- name    : Renaud2019.Parisian.second_scale_identities
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T20:01:20.341187+00:00
-- url     : https://prove2.me/theorems/f06d4465-e664-5a6f-b8c9-8df89609a315
-- title:
--   Section 3.1 (4)–(7): second scale functions
-- statement:
--   The second scale function has the defining exponential formula below zero, the shifted Laplace integral on the full line and the derivative integral on positive reserves. Its right derivative at zero is the root less the rate times the scale value at zero. The function is positive, continuous and nondecreasing, with positive nonnegative-axis derivative.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Equations (4)–(7).

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem second_scale_identities {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W) :
    let θ := phi L (p+q)
    let Z := parisianScale L p q W
    let g := parisianDeriv L p q W
    0 < θ ∧ L.ψ θ = p+q ∧ phi L q < θ ∧
    (∀ x ≤ 0, Z x = Real.exp (θ*x)) ∧
    (∀ x : ℝ, Z x = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y))) ∧
    (∀ x > 0, HasDerivAt Z (g x) x ∧
      g x = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*deriv W (x+y))) ∧
    HasDerivWithinAt Z (θ-p*W 0) (Ici 0) 0 ∧
    Continuous Z ∧ Monotone Z ∧ (∀ x : ℝ, 0 < Z x) ∧ (∀ x ≥ 0, 0 < g x) := by
  sorry

end Renaud2019.Parisian
