-- Prove2me | Theorems.hex_de.hex_e2.Thm_AvramDividend_Penalty2015_lemma3_4
-- name    : AvramDividend.Penalty2015.lemma3_4
-- status  : Open
-- author  : @WillR
-- created : 2026-12-01T19:10:10.227823+00:00
-- url     : https://prove2.me/theorems/dee23902-187b-536c-9469-5cfca2a6fe18
-- title:
--   Lemma 3.4 (Affine penalty generator and stopped supermartingale)
-- statement:
--   For a Borel payoff with an integrable jump tail, the discounted generator of its affine extension has two equivalent integral representations. If this generator is nonpositive above the boundary and the absolute overshoot residual has a uniform integrable bound, the discounted extension stopped on downward entrance is a supermartingale.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Lemma 3.4.

import Definitions.hex_c6.hex_70.Def_AvramDividend_Penalty2015_Generator

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology Interval

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem lemma3_4 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q a b : ℝ) (hq : 0 < q) (w : ℝ → ℝ)
    (hw : Measurable (fun x : Iic a => w x.1)) (hwInt : HasIntegrablePayoffTail L.ν a w) :
    let f := affinePayoff a b w
    let η := ∫ ω, L.X 1 ω ∂P
    (∀ x : ℝ, a < x →
      penaltyGenerator L q a w f x =
        b * η - q * f x + (∫ z in Iio 0, f (x + z) - f x - z * b ∂L.ν) ∧
      penaltyGenerator L q a w f x =
        b * η - q * f x + (∫ z in Iio (a - x), affineResidual a b w x z ∂L.ν)) ∧
    ((∀ x : ℝ, a < x → penaltyGenerator L q a w f x ≤ 0) →
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : ℝ, a < x →
        (∫⁻ z in Iio (a - x), ENNReal.ofReal |affineResidual a b w x z| ∂L.ν) ≤ C) →
      ∀ x : ℝ, a ≤ x →
        Supermartingale
          (stoppedPayoff q (surplus L x) f (entranceTime (surplus L x) (Iio a))) 𝓕 P) := by
  sorry

end AvramDividend.Penalty2015
