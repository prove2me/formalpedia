-- Prove2me | Theorems.hex_f7.hex_0b.Thm_Renaud2019_Parisian_main_resultsV2
-- name    : Renaud2019.Parisian.main_resultsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:57:55.291549+00:00
-- url     : https://prove2.me/theorems/f70bb920-605e-5a07-881e-ffc4301e3385
-- title:
--   Cumulative Parisian dividend-control results of Renaud (2019), corrected zero interface
-- statement:
--   The conjunction of all sixteen original source obligations, with the pointwise generator condition corrected only at zero reserve for a pure-jump unbounded-variation process. The optimal-barrier theorem and every other milestone are unchanged.
-- source:
--   Renaud (2019), Section 4, corrected interface at zero; https://doi.org/10.3390/risks7030073

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem main_resultsV2 :
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q),
    (IsProbabilityMeasure (exponentialThreshold p) ∧
    ∀ x : ℝ, ∀ D : ℝ≥0 → Ω → ℝ, IsParisianPolicy L x D →
      clockPolicyValue L p q x D = occupationPolicyValue L p q x D)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q),
    ((∃ (Q : Measure (ℕ → ℝ≥0)) (T : ℕ → (ℕ → ℝ≥0) → ℝ≥0),
      IsPoissonClock Q p T) ∧
    ∀ {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ)
      (T : ℕ → Ξ → ℝ≥0), IsPoissonClock Q p T →
      ∀ x : ℝ, ∀ D : ℝ≥0 → Ω → ℝ, IsParisianPolicy L x D →
      (∀ (ω : Ω) (s : ℝ≥0),
        Q {η | (s : ℝ≥0∞) < poissonRuin (riskProcess L x D) T ω η} =
          ENNReal.ofReal (Real.exp (-p*(negativeOccupation (riskProcess L x D) s ω).toReal))) ∧
      poissonPolicyValue Q T L q x D = clockPolicyValue L p q x D)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (r : ℝ) (hr : 0 ≤ r),
    (IsGreatest {a : ℝ | 0 ≤ a ∧ L.ψ a = r} (phi L r) ∧
    ∀ x b : ℝ, x ≤ b →
      (∫⁻ ω, finiteDiscount r (firstUp L x b ω) ∂P) =
        ENNReal.ofReal (Real.exp (-phi L r*(b-x))))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W),
    ((∀ x < 0, optimalValue L p q x =
      ENNReal.ofReal (Real.exp (phi L (p+q)*x))*optimalValue L p q 0) ∧
    ∀ b ≥ 0, ∀ x < 0, actualBarrierValue L p q b x =
      ENNReal.ofReal (Real.exp (phi L (p+q)*x))*actualBarrierValue L p q b 0)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (q : ℝ) (hq : 0 ≤ q) (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsParisianPolicy L x D),
    (Tendsto (fun p : ℝ => clockPolicyValue L p q x D) (𝓝[>] 0)
      (𝓝 (noRuinValue L q x D)) ∧
    (noRuinValue L q x D < ⊤ → Tendsto (fun p : ℝ => clockPolicyValue L p q x D) atTop
      (𝓝 (classicalPolicyValue L q x D))))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (q : ℝ) (hq : 0 ≤ q) (hroot : 0 < phi L q),
    (∀ x : ℝ, ∀ D : ℝ≥0 → Ω → ℝ, IsParisianPolicy L x D →
      noRuinValue L q x D ≤ ENNReal.ofReal (max 0 x+1/phi L q) ∧
      noRuinValue L q x D < ⊤)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W),
    (let θ := phi L (p+q)
    let Z := parisianScale L p q W
    let g := parisianDeriv L p q W
    0 < θ ∧ L.ψ θ = p+q ∧ phi L q < θ ∧
    (∀ x ≤ 0, Z x = Real.exp (θ*x)) ∧
    (∀ x : ℝ, Z x = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y))) ∧
    (∀ x > 0, HasDerivAt Z (g x) x ∧
      g x = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*deriv W (x+y))) ∧
    HasDerivWithinAt Z (θ-p*W 0) (Ici 0) 0 ∧
    Continuous Z ∧ Monotone Z ∧ (∀ x : ℝ, 0 < Z x) ∧ (∀ x ≥ 0, 0 < g x))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W),
    (∀ x a : ℝ, x ≤ a → 0 ≤ a →
      killedUpValue L p q x a =
        ENNReal.ofReal (parisianScale L p q W x / parisianScale L p q W a))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W),
    (∀ b x : ℝ, 0 ≤ b →
      IsParisianPolicy L x (barrierStrategy L x b) ∧
      actualBarrierValue L p q b x = ENNReal.ofReal (barrierProfile L p q W b x))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q)
    (hlc : LogConvexTail L),
    (let g := parisianDeriv L p q W
    ContDiffOn ℝ 1 W (Ioi 0) ∧ LoeffenRenaud2010.LogConvex (deriv W) ∧
    LoeffenRenaud2010.LogConvex g ∧ StrictConvexOn ℝ (Ici 0) g ∧ ContinuousOn g (Ici 0) ∧
    Tendsto g atTop atTop ∧
    IsGreatest (classicalMinimisers W) (classicalBarrier W) ∧
    StrictMonoOn g (Ioi (classicalBarrier W)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q)
    (hlc : LogConvexTail L),
    (let b := parisianBarrier L p q W
    let θ := phi L (p+q)
    let g := parisianDeriv L p q W
    IsGreatest (parisianMinimisers L p q W) b ∧
    0 ≤ b ∧ b ≤ classicalBarrier W ∧
    (0 < b ↔ ((θ*g 0/p : ℝ) : EReal) < derivZeroPlus W) ∧
    (0 < b ↔
      (0 < L.σ ∧ θ^2/p < 2/L.σ^2) ∨
      (L.σ = 0 ∧ L.ν (Iio (0 : ℝ)) = ⊤) ∨
      (L.σ = 0 ∧ L.ν (Iio (0 : ℝ)) < ⊤ ∧
        L.drift*θ/p*(θ-p/L.drift) <
          (q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q)
    (hlc : LogConvexTail L),
    (let b := parisianBarrier L p q W
    let f := barrierProfile L p q W b
    (∀ x : ℝ, x < 0 ∨ (0 < x ∧ x ≤ b) → killedGenerator L p q f x = 0) ∧
    (∀ x > 0, 1 ≤ deriv f x) ∧
    VerificationRegular L f ∧ (∀ x : ℝ, 0 ≤ f x) ∧
    ((0 < L.σ ∨ L.BoundedVariation) → killedGenerator L p q f 0 ≤ 0))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q)
    (hlc : LogConvexTail L),
    (let b := parisianBarrier L p q W
    let f := barrierProfile L p q W b
    ∀ x > b, killedGenerator L p q f x ≤ 0)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (f : ℝ → ℝ) (D : ℝ → ℝ≥0 → Ω → ℝ)
    (hD : RealisesValue L p q f D)
    (hreg : VerificationRegular L f)
    (hgen : ∀ x : ℝ, (x ≠ 0 ∨ 0 < L.σ ∨ L.BoundedVariation) →
      killedGenerator L p q f x ≤ 0)
    (hgrad : ∀ x > 0, 1 ≤ deriv f x),
    (∀ x : ℝ, clockPolicyValue L p q x (D x) = optimalValue L p q x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q)
    (hlc : LogConvexTail L),
    (IsOptimalBarrier L p q (parisianBarrier L p q W) ∧
    ∀ x : ℝ, optimalValue L p q x =
      ENNReal.ofReal (barrierProfile L p q W (parisianBarrier L p q W) x))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p : ℝ) (hp : 0 < p)
    (d lam mu : ℝ) (hmodel : ExponentialClaims L d lam mu)
    (W : ℝ → ℝ) (hW : IsScaleFunction L 0 W),
    (LogConvexTail L ∧ (∀ b ≥ 0, actualBarrierValue L p 0 b 0 < ⊤) ∧
    (⨆ (b : ℝ) (_ : 0 ≤ b), actualBarrierValue L p 0 b 0) = ⊤ ∧
    optimalValue L p 0 0 = ⊤ ∧
    ¬ ∃ b : ℝ, IsOptimalBarrier L p 0 b)) := by
  sorry

end Renaud2019.Parisian
