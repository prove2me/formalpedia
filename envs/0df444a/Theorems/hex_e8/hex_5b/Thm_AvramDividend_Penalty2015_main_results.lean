-- Prove2me | Theorems.hex_e8.hex_5b.Thm_AvramDividend_Penalty2015_main_results
-- name    : AvramDividend.Penalty2015.main_results
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:26:49.524502+00:00
-- url     : https://prove2.me/theorems/e85b69c7-35af-5fea-98a2-589c65c34269
-- title:
--   Cumulative results of Avram, Palmowski and Pistorius (2015)
-- statement:
--   The cumulative objective is the conjunction of the complete formal propositions of all 41 numbered mission milestones, independently universally quantified over their own hypotheses. It includes dynamic programming and stochastic verification, Gerber–Shiu identities, single and mixed bands, analytical optimality conditions, recursive multi-band policies, uniqueness of stochastic HJB solutions, and the exponential-claims examples. Each proposition must be established to complete the mission.
--
--   The cumulative goal uses the corrected inclusive payoff, positive-fee convolution and zero-reflection boundary conditions.
--
--   The cumulative goal includes the explicitly conditional corrected positive-fee recursion and the transfinite initial-segment formulation.
-- source:
--   Original derived conjunction of the 41 mission targets from Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038.

import Definitions.hex_c6.hex_70.Def_AvramDividend_Penalty2015_Generator
import Definitions.hex_45.hex_9b.Def_AvramDividend_Penalty2015_GerberShiu
import Definitions.hex_7a.hex_8c.Def_AvramDividend_Penalty2015_LocalVerification
import Definitions.hex_ff.hex_8c.Def_AvramDividend_Penalty2015_BandCriteria
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Definitions.hex_f6.hex_5e.Def_AvramDividend_Penalty2015_ControlledVerification
import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
import Definitions.hex_a0.hex_50.Def_AvramDividend_Penalty2015_RecursiveBands
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem main_results :
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w),
    (let v := optimalValue L .through q K w
    (∀ (x : ℝ), 0 ≤ x → ∀ T : Ω → ℝ≥0∞, IsStoppingTime 𝓕 T →
      v x = sSup {r : ℝ | ∃ D : ℝ≥0 → Ω → ℝ,
        IsPolicy L q K x D ∧ r = ∫ ω, continuationCash L .through q K x w v D T ω ∂P}) ∧
    (∀ x ≥ 0, ∀ D : ℝ≥0 → Ω → ℝ, IsPolicy L q K x D →
      Supermartingale (controlledValueProcess L .through q K x w v D) 𝓕 P))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w),
    (let v := optimalValue L .through q K w
    ContinuousOn v (Ici 0) ∧ GradientBound K v (Ici 0) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ y ≥ 0, ∀ D : ℝ≥0 → Ω → ℝ,
      IsPolicy L q K y D →
      (∫ ω, |discountedPayoff q (controlledSurplus L y D) w
        (strictRuin L y D) ω| ∂P) ≤ C) ∧
    (∀ x ≥ 0, ∃ C : ℝ≥0∞, C < ⊤ ∧
      (lintegral P (fun ω => (⨆ (D : {D : ℝ≥0 → Ω → ℝ // IsPolicy L q K x D}) (t : ℝ≥0),
        ENNReal.ofReal
          ((if (t : ℝ≥0∞) < strictRuin L x D.1 ω then
              Real.exp (-q * (t : ℝ)) * controlledSurplus L x D.1 t ω else 0) +
            stoppedRegulator q D.1
              (fun ξ => min (t : ℝ≥0∞) (strictRuin L x D.1 ξ)) ω +
            (∫ s in Icc (0 : ℝ) (t : ℝ), Real.exp (-q * s) *
              ((⨆ u : Icc (0 : ℝ≥0) s.toNNReal, L.X u.1 ω) -
                ⨅ u : Icc (0 : ℝ≥0) s.toNNReal, L.X u.1 ω)))))) ≤ C) ∧
    (∀ x ≥ 0, v 0 - K ≤ v x - x ∧ v x - x ≤ 1 / phi L q) ∧
    ∀ x ≥ 0, ∀ D : ℝ≥0 → Ω → ℝ, IsPolicy L q K x D →
      Supermartingale (controlledValueProcess L .through q K x w v D) 𝓕 P ∧
      UniformIntegrable (controlledValueProcess L .through q K x w v D) 1 P)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q a b : ℝ) (hq : 0 < q) (w : ℝ → ℝ)
    (hw : Measurable (fun x : Iic a => w x.1)) (hwInt : HasIntegrablePayoffTail L.ν a w),
    (let f := affinePayoff a b w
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
          (stoppedPayoff q (surplus L x) f (entranceTime (surplus L x) (Iio a))) 𝓕 P))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w),
    (let v := optimalValue L .through q K w
    IsLocalSupersolution L q K w v (Ici 0) ∧
    (∀ g : ℝ → ℝ, IsLocalSupersolution L q K w g (Ici 0) →
      ∀ x ≥ 0, v x ≤ g x) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b →
      IsLocalSupersolution L q K w v (Icc a b) ∧
      ∀ g : ℝ → ℝ, IsLocalSupersolution L q K w g (Icc a b) →
        (∀ x ∈ Ico 0 a, g x = v x) → g b = v b →
        (¬ L.BoundedVariation → g a = v a) →
        ∀ x ≤ b, v x ≤ g x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w),
    (let v := optimalValue L .through q K w
    (∀ a b : ℝ, 0 ≤ a → a < b →
      ∀ (D : ℝ → ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ),
        IsLocalSupersolution L q K w g (Ici 0) →
        (∀ x ∈ Icc a b, IsPolicy L q K x (D x)) →
        (∀ x ∈ Icc a b, g x = ∫ ω,
          continuationCash L .through q K x w v (D x)
            (entranceTime (controlledSurplus L x (D x)) (Iio a)) ω ∂P) →
        ∀ x ∈ Icc a b, v x = ∫ ω,
          continuationCash L .through q K x w v (D x)
            (entranceTime (controlledSurplus L x (D x)) (Iio a)) ω ∂P) ∧
    ∀ (D : ℝ → ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ),
      IsLocalSupersolution L q K w g (Ici 0) →
      (∀ x ≥ 0, IsPolicy L q K x (D x) ∧
        g x = policyValue L .through q K x w (D x)) →
      g = v ∧ ∀ x ≥ 0, policyValue L .through q K x w (D x) = v x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (hν : L.ν (Iio (0 : ℝ)) < ⊤),
    (let v := optimalValue L .through q K w
    ∃ y ≥ 0, ∀ x ≥ y, v x = x - y + v y)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w),
    (let v := optimalValue L .through q K w
    ∀ I : Set ℝ, I.Nonempty → IsClosed I → OrdConnected I → I ⊆ Ici 0 →
      IsControlledSupersolution L .through q K w v I ∧
      ∀ H : ℝ → ℝ, IsControlledSupersolution L .through q K w H I →
        ∀ x ∈ I, v x ≤ H x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (g : ℝ → ℝ) (I : Set ℝ) (hI : I.Nonempty)
    (hg : IsLocalSupersolution L q K w g I),
    ((∀ x ∈ I, ∀ D : ℝ≥0 → Ω → ℝ, IsPolicy L q K x D →
      (∫ ω, controlledLocalProcess L .through q K x w g D I 0 ω ∂P) ≤ g x ∧
      Supermartingale (controlledLocalProcess L .through q K x w g D I) 𝓕 P ∧
      UniformIntegrable (controlledLocalProcess L .through q K x w g D I) 1 P) ∧
    (DominatesBoundary L I (optimalValue L .through q K w) g →
      IsControlledSupersolution L .through q K w g I))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (a : ℝ) (w : ℝ → ℝ) (hw : IsPayoff L.ν a w),
    (let F := gerberFunction L q W (shiftPayoff a w)
    IsPayoff L.ν 0 (shiftPayoff a w) ∧ IsGerberShiu L q a w F ∧ F 0 = w a ∧
    (¬ L.BoundedVariation → HasDerivWithinAt F (derivWithin w (Iic a) a) (Ici 0) 0) ∧
    (∀ x : ℝ, 0 ≤ x → ∃ d, HasDerivWithinAt F d (Ici x) x) ∧
    (ContinuousOn w (Iic a) → Continuous F) ∧
    (ContDiffOn ℝ 1 w (Iic a) → ¬ L.BoundedVariation → ContDiff ℝ 1 F))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPayoff L.ν 0 w),
    (∀ x : ℝ,
      let payoff := discountedPayoff q (surplus L x) w (entranceTime (surplus L x) (Iio 0))
      Integrable payoff P ∧
        (∫ ω, payoff ω ∂P) = gerberFunction L q W w x - W x * gerberCoefficient L q w)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (a : ℝ) (w : ℝ → ℝ) (hw : IsPayoff L.ν a w),
    (∀ b δ β x : ℝ, a < x → x < b →
      let X := surplus L x
      let Tdown := entranceTime X (Iio a)
      let Tup := entranceTime X (Ioi b)
      let F := gerberFunction L q W (shiftPayoff a w)
      let D := upperRegulator X b
      let Y := fun t ω => X t ω - D t ω
      let τ := entranceTime Y (Iio a)
      let down := fun ω => if Tdown ω < Tup ω then discountedPayoff q X w Tdown ω else 0
      let up := fun ω => if Tup ω < Tdown ω then
        discountedPayoff q X (fun _ => 1) Tup ω else 0
      let reflected := discountedPayoff q Y w τ
      let dividends := stoppedRegulator q D τ
      Integrable down P ∧ Integrable up P ∧ Integrable reflected P ∧ Integrable dividends P ∧
      ((∫ ω, down ω ∂P) + δ * (∫ ω, up ω ∂P) =
        F (x - a) + W (x - a) * ((δ - F (b - a)) / W (b - a))) ∧
      ((∫ ω, reflected ω ∂P) + β * (∫ ω, dividends ω ∂P) =
        F (x - a) + W (x - a) *
          ((β - derivWithin F (Ici (b - a)) (b - a)) /
            derivWithin W (Ici (b - a)) (b - a))))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPayoff L.ν 0 w),
    (let F := gerberFunction L q W w
    let J := jumpPayoff L.ν w
    ContinuousOn F (Ici 0) ∧ F 0 = w 0 ∧
      (∀ x : ℝ, 0 ≤ x →
        IntervalIntegrable J volume 0 x ∧
          F x = L.σ ^ 2 / 2 * derivWithin w (Iic 0) 0 * W x + w 0 * secondScale q W x -
            (∫ y in (0 : ℝ)..x, W (x - y) * J y)) ∧
      (L.BoundedVariation → ∃ j : ℝ, Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 j)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPayoff L.ν 0 w),
    (let F := gerberFunction L q W w
    let J := gerberSource L q w
    let b := derivWithin w (Iic 0) 0
    let d := fun x : ℝ => derivWithin F (Ici x) x
    Tendsto (fun x => F x / W x) atTop (𝓝 (gerberCoefficient L q w)) ∧
    (∀ x : ℝ, 0 < x →
      ∃ dl jLeft : ℝ,
        HasDerivWithinAt F dl (Iic x) x ∧
        HasDerivWithinAt F (d x) (Ici x) x ∧ Tendsto J (𝓝[<] x) (𝓝 jLeft) ∧
        d x = b - (∫ y in Ico (0 : ℝ) x, J (x - y) ∂stieltjesMeasure W) ∧
        d x = dl - W 0 * (J x - jLeft)) ∧
    (¬ L.BoundedVariation → HasDerivWithinAt F b (Ici 0) 0) ∧
    (L.BoundedVariation → ∃ j : ℝ, Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 j) ∧
      HasDerivWithinAt F (b - W 0 * j) (Ici 0) 0) ∧
    (∀ x : ℝ, 0 < x → ContinuousWithinAt d (Ici x) x) ∧
    (ContDiffOn ℝ 1 w (Iic 0) → ContinuousOn d (Ioi 0)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (a : ℝ),
    ((∀ v : ℝ,
      (0 ≤ v ∨ IntegrableOn (fun z => Real.exp (v * z)) (Iic (-1 : ℝ)) L.ν) →
      IsGerberShiu L q a (fun x => Real.exp (v * (x - a))) (exponentialScale L q W v)) ∧
    (∀ k : ℕ, 1 ≤ k →
      IntegrableOn (fun z : ℝ => |z| ^ k) (Iio (-1 : ℝ)) L.ν →
        IsGerberShiu L q a (fun x => (x - a) ^ k) (polynomialScale L q W k)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (l b : ℝ) (hb : BandLevels K 0 l b) (hbpos : 0 < b),
    (∀ x ≥ 0, actualBandValue L q K w l b x =
      bandProfile K W (gerberFunction L q W w) w l b x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w),
    (let F := gerberFunction L q W w
    ∃ l b : ℝ, IsLastBand K 0 W F l b ∧
      ∀ x ∈ Icc 0 b, IsPolicy L q K x (singleBandDividends L K x l b) ∧
        optimalValue L .through q K w x =
        actualBandValue L q K w l b x ∧
        actualBandValue L q K w l b x = bandProfile K W F w l b x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w),
    (let F := gerberFunction L q W w
    (∀ l b : ℝ, IsLastBand K 0 W F l b → K = 0 → 0 < b →
      let v := bandProfile K W F w l b
      ∀ c > 0, (derivWithin W (Ici (b + c)) (b + c)) *
        (bandGain K W F l (b + c) - bandGain K W F l b) =
        (∫ y in Ico (0 : ℝ) c, bandResidual L q b v (c - y) ∂stieltjesMeasure W) ∧
        (∫ y in Ico (0 : ℝ) c, bandResidual L q b v (c - y) ∂stieltjesMeasure W) < 0) ∧
    (∀ l b : ℝ, IsLastBand K 0 W F l b → 0 < K →
      let v := bandProfile K W F w l b
      (L.BoundedVariation ∨ HasDerivWithinAt v 1 (Iic b) b) →
      ∀ c > 0,
        (W (b + c) - W l) *
          (bandGain K W F l (b + c) - bandGain K W F l b) =
          (∫ y in Ioo (0 : ℝ) c, W (c - y) * bandResidual L q b v y) ∧
        (∫ y in Ioo (0 : ℝ) c, W (c - y) * bandResidual L q b v y) < 0) ∧
    (∀ l b : ℝ, BandLevels K 0 l b → 0 < b →
      let v := bandProfile K W F w l b
      ((∀ y > 0, bandResidual L q b v y ≤ 0) ↔
        CompletelyMonotoneAbove (phi L q) (residualTransform L q b v))) ∧
    (∀ l ≥ 0, ∃ c > l, AntitoneOn (bandGain K W F l) (Ici c)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (l b : ℝ) (hb : IsLastBand K 0 W (gerberFunction L q W w) l b)
    (hsub : ∃ x > b, actualBandValue L q K w l b x < optimalValue L .through q K w x),
    (let f := shiftPayoff b (bandProfile K W (gerberFunction L q W w) w l b)
    (K = 0 → IsMixedReward L q W f) ∧
    (0 < K → IsImpulseMixedReward L q K W f))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (f : ℝ → ℝ) (hf : IsMixedReward L q W f)
    (a l b : ℝ) (ha : 0 ≤ a) (hb : BandLevels K a l b) (hab : a < b),
    ((∀ x ≥ 0, actualMixedBand L q K f a l b x =
      mixedBandProfile L q K W f a l b x) ∧
    ∀ x ≥ 0, actualWaiting L q K f a b x = waitingProfile L q W f a b x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (f : ℝ → ℝ) (hf : IsMixedReward L q W f),
    (let A := mixedAlpha L q K W f
    let B := waitingAlpha L q W f
    (K = 0 → 0 < A ∧ A < ⊤ ∧
      ∃ l b : ℝ, IsLastBand K A.toReal W (shiftedGerber L q W f A.toReal) l b ∧
        bandGain K W (shiftedGerber L q W f A.toReal) (l - A.toReal) (b - A.toReal) = 0 ∧
        (¬ L.BoundedVariation → A.toReal < b) ∧
        ∀ u ∈ Ioo 0 A.toReal, penaltyGenerator L q 0 f f u ≤ 0) ∧
    (0 < K → 0 < B ∧ B < ⊤ ∧
      (∃ b : ℝ, IsLastWaiting L q W f B.toReal b ∧ waitingGain L q W f B.toReal b = 0) ∧
      (∀ u ∈ Ioo 0 B.toReal, penaltyGenerator L q 0 f f u ≤ 0) ∧
      (A < ⊤ → 0 < A ∧ ∃ l b : ℝ,
        IsLastBand K A.toReal W (shiftedGerber L q W f A.toReal) l b ∧ A.toReal < b ∧
        bandGain K W (shiftedGerber L q W f A.toReal) (l - A.toReal) (b - A.toReal) = 0)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (f : ℝ → ℝ) (hf : IsMixedReward L q W f),
    (let A := mixedAlpha L q K W f
    let B := waitingAlpha L q W f
    ((K = 0 ∨ (0 < K ∧ A ≤ B)) → A < ⊤ ∧
      ∃ l b : ℝ, IsLastBand K A.toReal W (shiftedGerber L q W f A.toReal) l b ∧
        ∀ x ∈ Icc 0 b, mixedValue L q K f x = actualMixedBand L q K f A.toReal l b x ∧
          mixedValue L q K f x = (if x < A.toReal then f x
            else shiftedGerber L q W f A.toReal (x - A.toReal))) ∧
    ((0 < K ∧ B < A) → B < ⊤ ∧
      ∃ b : ℝ, IsLastWaiting L q W f B.toReal b ∧
        ∀ x ∈ Icc 0 b, mixedValue L q K f x = actualWaiting L q K f B.toReal b x ∧
          mixedValue L q K f x = (if x < B.toReal then f x
            else shiftedGerber L q W f B.toReal (x - B.toReal))))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q : ℝ) (hq : 0 < q) (w g : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (hg : IsHJBCandidate L w g) {n : ℕ} (I : Fin n → Set ℝ)
    (hI : IsIntervalPartition I)
    (hDiff : ¬ L.BoundedVariation → ∀ y : ℝ, 0 < y →
      (∃ i : Fin n, y ∈ frontier (I i)) → DifferentiableAt ℝ g y)
    (hLocal : ∀ i : Fin n, ∀ x ∈ I i, Supermartingale (localProcess L q x g (I i)) 𝓕 P),
    (∀ x ≥ 0, Supermartingale (localProcess L q x g (Ici 0)) 𝓕 P ∧
      UniformIntegrable (localProcess L q x g (Ici 0)) 1 P)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K) (w g : ℝ → ℝ) (hw : IsPenalty L.ν w)
    {n : ℕ} (I : Fin n → Set ℝ) (hI : IsIntervalPartition I)
    (hDiff : ¬ L.BoundedVariation → ∀ y : ℝ, 0 < y →
      (∃ i : Fin n, y ∈ frontier (I i)) → DifferentiableAt ℝ g y)
    (hLocal : ∀ i, IsLocalSupersolution L q K w g (I i)),
    (∀ x ≥ 0, Supermartingale (localProcess L q x g (Ici 0)) 𝓕 P ∧
      UniformIntegrable (localProcess L q x g (Ici 0)) 1 P)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (hUV : ¬ L.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w g : ℝ → ℝ) (hw : IsPenalty L.ν w) (hg : IsHJBCandidate L w g)
    (a : ℝ) (ha : 0 < a) (hDiff : DifferentiableAt ℝ g a)
    (hLower : ∀ x ∈ Icc 0 a, Supermartingale (localProcess L q x g (Icc 0 a)) 𝓕 P)
    (hUpper : ∀ x ∈ Ici a, Supermartingale (localProcess L q x g (Ici a)) 𝓕 P)
    (x : ℝ) (hx : 0 ≤ x) (s t : ℝ≥0) (hst : s < t),
    (∃ ε : ℕ → ℝ, Antitone ε ∧ (∀ n, 0 < ε n ∧ 2 * ε n < a) ∧
      Tendsto ε atTop (𝓝 0) ∧
      ∀ᵐ ω ∂P, ∃ u : ℝ, u ≤ 0 ∧
        Tendsto (fun n =>
          condExp (𝓕 s) P (fun ξ =>
            insideBandIncrements L q x g a (ε n) t ξ -
              insideBandIncrements L q x g a (ε n) s ξ) ω) atTop (𝓝 u))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (hUV : ¬ L.BoundedVariation) (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w g : ℝ → ℝ) (hw : IsPenalty L.ν w) (hg : IsHJBCandidate L w g)
    (a : ℝ) (ha : 0 < a) (hDiff : DifferentiableAt ℝ g a),
    (∀ η > 0, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ x ∈ Icc (a - 2 * ε) (a + 2 * ε),
        let X := surplus L x
        let T := exitTime X (Icc (a - 2 * ε) (a + 2 * ε))
        |(∫ ω, discountedPayoff q X g T ω ∂P) - g x| ≤ ε * (η + C * W (4 * ε)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (l b : ℝ) (hb : IsLastBand K 0 W (gerberFunction L q W w) l b),
    (let F := gerberFunction L q W w
    let v := bandProfile K W F w l b
    let opt := ∀ x ≥ 0, actualBandValue L q K w l b x = optimalValue L .through q K w x
    (opt ↔ ∀ y > 0, bandResidual L q b v y ≤ 0) ∧
    (opt ↔ CompletelyMonotoneAbove (phi L q) (residualTransform L q b v)) ∧
    (AntitoneOn (bandGain K W F l) (Ioi b) → opt))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (l b : ℝ) (hb : IsLastBand K 0 W (gerberFunction L q W w) l b),
    (let F := gerberFunction L q W w
    (UnimodalGain (bandGain K W F l) l →
      ∀ x ≥ 0, actualBandValue L q K w l b x = optimalValue L .through q K w x) ∧
    (K = 0 → AntitoneOn (fun x => bandGain 0 W F x x) (Ici 0) →
      ∀ x ≥ 0, actualBandValue L q 0 w 0 0 x = optimalValue L .through q 0 w x))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (b : ℝ) (hb : 0 < b) (hzero : K = 0)
    (hbest : IsLastBand K 0 W (gerberFunction L q W w) b b)
    (ρ : ℝ → ℝ) (hρ : ∀ z < 0, 0 ≤ ρ z)
    (hmeasure : L.ν = volume.withDensity (fun z => if z < 0 then ENNReal.ofReal (ρ z) else 0))
    (hconvex : ConvexOn ℝ (Iio 0) ρ)
    (hsevere : w 0 ≤ actualBandValue L q 0 w 0 0 0 ∧
      ∀ x ≤ 0, ∀ y ≤ 0, w (x + y) - w y ≤ x),
    (∀ x ≥ 0, actualBandValue L q 0 w b b x = optimalValue L .through q 0 w x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (lower upper : ℝ) (hLower : 0 ≤ lower) (hLevels : lower ≤ upper)
    (hImpulse : 0 < K → lower < upper),
    (let F := gerberFunction L q W w
    let G := bandGain K W F lower
    (∀ x : ℝ, upper < x → G x ≤ G upper) →
    AntitoneOn G (Ioi upper) →
    CompletelyMonotoneAbove (phi L q) (antitoneBandTransform L q W G upper))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (f : ℝ → ℝ) (hf : IsMixedReward L q W f)
    (g : ℝ → ℝ) (hg : IsLocalSupersolution L q K f g (Ici 0))
    (hdom : ∀ x ≥ 0, f x ≤ g x)
    (c a l b : ℝ) (hc : 0 ≤ c) (hca : c ≤ a) (hband : BandLevels K a l b),
    (((∀ x ∈ Icc c b, g x = actualMixedBand L q K f a l b x) →
      ∀ x ∈ Icc c b, mixedValue L q K f x = actualMixedBand L q K f a l b x) ∧
    ((∀ x ∈ Icc c b, g x = actualWaiting L q K f a b x) →
      ∀ x ∈ Icc c b, mixedValue L q K f x = actualWaiting L q K f a b x))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (f : ℝ → ℝ) (hf : IsMixedReward L q W f),
    (let A := if K = 0 then mixedAlpha L q K W f else waitingAlpha L q W f
    ∀ u : ℝ, 0 < u → ENNReal.ofReal u < A → penaltyGenerator L q 0 f f u ≤ 0)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (f : ℝ → ℝ) (hf : IsMixedReward L q W f),
    (let A := mixedAlpha L q K W f
    let B := waitingAlpha L q W f
    ((K = 0 ∨ (0 < K ∧ A ≤ B)) → ∀ l b : ℝ,
      IsLastBand K A.toReal W (shiftedGerber L q W f A.toReal) l b →
      ((∀ x ≥ 0, actualMixedBand L q K f A.toReal l b x = mixedValue L q K f x) ↔
        CompletelyMonotoneAbove (phi L q) (residualTransform L q b
          (mixedBandProfile L q K W f A.toReal l b)))) ∧
    ((0 < K ∧ B < A) → ∀ b : ℝ, IsLastWaiting L q W f B.toReal b →
      ((∀ x ≥ 0, actualWaiting L q K f B.toReal b x = mixedValue L q K f x) ↔
        CompletelyMonotoneAbove (phi L q) (residualTransform L q b
          (waitingProfile L q W f B.toReal b)))))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (l b : ℝ) (hb : IsLastBand K 0 W (gerberFunction L q W w) l b)
    (S : BandStage)
    (hsep : IsMixedReward L q W
      (shiftPayoff b (bandProfile K W (gerberFunction L q W w) w l b)))
    (hS : IsNextStage L q K W b (bandProfile K W (gerberFunction L q W w) w l b) S),
    (let v := bandProfile K W (gerberFunction L q W w) w l b
    let R : BandRecursion :=
      ⟨{0, S.start}, fun i => if i = 0 then ⟨0, l, b, v⟩ else S⟩
    ¬ CompletelyMonotoneAbove (phi L q) (residualTransform L q b v) ∧
    (∀ x ≥ 0, ∃ D : ℝ≥0 → Ω → ℝ, IsMultiBandPolicy L q K x R D ∧
      policyValue L .through q K x w D = S.profile x) ∧
    (∀ x ∈ Icc 0 S.upper, optimalValue L .through q K w x = S.profile x) ∧
    ((∀ x ≥ 0, optimalValue L .through q K w x = S.profile x) ↔
      CompletelyMonotoneAbove (phi L q) (residualTransform L q S.upper S.profile)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (hsep : HasRecursiveSeparation L q K W w),
    (∃ R : BandRecursion, IsRecursiveBands L q K W w R ∧
      ∀ x ≥ 0, ∃ D : ℝ≥0 → Ω → ℝ, IsMultiBandPolicy L q K x R D ∧
        policyValue L .through q K x w D = optimalValue L .through q K w x ∧
        optimalValue L .through q K w x = recursiveProfile R x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (hsep : HasRecursiveSeparation L q K W w)
    (R : BandRecursion) (hR : IsRecursiveBands L q K W w R),
    ((∀ i ∈ R.active, ∀ x ≥ 0, ∃ D : ℝ≥0 → Ω → ℝ,
      IsMultiBandPolicy L q K x (prefixBands R i) D ∧
      policyValue L .through q K x w D = (R.stage i).profile x) ∧
    (∀ i ∈ R.active, ∀ x ∈ Icc 0 (R.stage i).upper,
      (R.stage i).profile x = optimalValue L .through q K w x) ∧
    ∀ x ≥ 0, ∃ D : ℝ≥0 → Ω → ℝ, IsMultiBandPolicy L q K x R D ∧
      policyValue L .through q K x w D = recursiveProfile R x ∧
      recursiveProfile R x = optimalValue L .through q K w x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w),
    (let v := optimalValue L .through q K w
    IsStochasticSolution L q K w v ∧ HJBRegularity K v ∧
    ∀ g : ℝ → ℝ, IsStochasticSolution L q K w g → HJBRegularity K g → g = v)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (g : ℝ → ℝ) (hg : IsStochasticSolution L q K w g)
    (hreg : HJBRegularity K g)
    (x : ℝ) (hx : 0 ≤ x),
    (∃ D : ℝ≥0 → Ω → ℝ, IsAssociatedPolicy L q K x g D ∧
      g x ≤ (∫ ω, controlledValueProcess L .through q K x w g D 0 ω ∂P) ∧
      Submartingale (controlledValueProcess L .through q K x w g D) 𝓕 P ∧
      UniformIntegrable (controlledValueProcess L .through q K x w g D) 1 P)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q a : ℝ) (hq : 0 < q) (ha : 0 < a)
    (g : ℝ → ℝ) (hg : Cadlag g) (hgPenalty : IsPenalty L.ν g)
    (hgCont : ContinuousAt g a) (b : ℝ) (hgLeft : HasDerivWithinAt g b (Iic a) a)
    (hM : ∀ x ∈ Icc 0 a, Martingale (localProcess L q x g (Icc 0 a)) 𝓕 P),
    (∀ x ∈ Icc 0 a,
      let X := surplus L x
      let D := upperRegulator X a
      let Y := fun t ω => X t ω - D t ω
      let τ := entranceTime Y (Iio 0)
      Martingale (fun t ω =>
        stoppedPayoff q Y g τ t ω - g (Y 0 ω) +
          b * stoppedRegulator q D (fun ξ => min (t : ℝ≥0∞) (τ ξ)) ω) 𝓕 P)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (g h : ℝ → ℝ) (hg : IsLocalSupersolution L q K w g (Ici 0))
    (hh : IsPolicySubsolution L q K w h) (hreg : HJBRegularity K h),
    (∀ x : ℝ, h x ≤ g x)) ∧
  (∀ (A₁ A₂ A₃ r₁ r₂ r₃ : ℝ)
    (hA₁ : 0 < A₁) (hA₃ : A₃ < 0) (hr₁₂ : r₂ < r₁) (hr₂₃ : r₃ < r₂),
    (let f := fun x : ℝ =>
      A₁ * Real.exp (r₁ * x) + A₂ * Real.exp (r₂ * x) + A₃ * Real.exp (r₃ * x)
    ∃ c : ℝ, (∀ x, f x = 0 ↔ x = c) ∧ 0 < deriv f c ∧
      (∀ x < c, f x < 0) ∧ (∀ x > c, 0 < f x) ∧
      ∀ h k : ℝ → ℝ, (∀ x > 0, 0 < k x) →
        (∀ x > 0, HasDerivAt h (k x * f x) x) →
        StrictAntiOn h (Ioc 0 c) ∧ StrictMonoOn h (Ioi 0 ∩ Ici c))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (p lam μ : ℝ) (hmodel : ExponentialClaims L p lam μ),
    ((∀ c v : ℝ, c < 0 → v < 0 → -μ < v →
      let w := fun x : ℝ => c * Real.exp (v * x)
      IsPenalty L.ν w →
      let F := gerberFunction L q W w
      ∃ l b : ℝ, IsLastBand K 0 W F l b ∧
        (∀ x ≥ 0, actualBandValue L q K w l b x = optimalValue L .through q K w x) ∧
        (K = 0 → ((q + lam)^2 - lam * μ * p ≥ -c * lam * q * μ^2 / (v + μ) →
          b = 0) ∧
          ((q + lam)^2 - lam * μ * p < -c * lam * q * μ^2 / (v + μ) →
            0 < b ∧ ∀ y > 0, reflectionStationary W F y = 0 ↔ y = b))) ∧
    (∀ c c₀ : ℝ, 0 ≤ c → c₀ ≤ 0 →
      let w := fun x : ℝ => c * x + c₀
      IsPenalty L.ν w →
      let F := gerberFunction L q W w
      ∃ l b : ℝ, IsLastBand K 0 W F l b ∧
        (∀ x ≥ 0, actualBandValue L q K w l b x = optimalValue L .through q K w x) ∧
        (K = 0 → ((q + lam)^2 - lam * μ * p ≥ lam * q * (c - c₀ * μ) →
          b = 0) ∧
          ((q + lam)^2 - lam * μ * p < lam * q * (c - c₀ * μ) →
            0 < b ∧ ∀ y > 0, reflectionStationary W F y = 0 ↔ y = b))))) := by
  sorry

end AvramDividend.Penalty2015
