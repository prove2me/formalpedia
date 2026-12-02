-- Prove2me | Theorems.hex_e5.hex_65.Thm_AvramDividend_Penalty2015_corollary10_1
-- name    : AvramDividend.Penalty2015.corollary10_1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:23:37.376522+00:00
-- url     : https://prove2.me/theorems/e565d0d9-bede-5048-a320-b4ecb00b9bf1
-- title:
--   Corollary 10.1 (Mixed local verification)
-- statement:
--   A stochastic supersolution that also dominates the stopping reward verifies a candidate mixed band or waiting strategy on any interval where it matches that strategy's actual payoff.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Corollary 10.1.

import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem corollary10_1 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (f : ℝ → ℝ) (hf : IsMixedReward L q W f)
    (g : ℝ → ℝ) (hg : IsLocalSupersolution L q K f g (Ici 0))
    (hdom : ∀ x ≥ 0, f x ≤ g x)
    (c a l b : ℝ) (hc : 0 ≤ c) (hca : c ≤ a) (hband : BandLevels K a l b) :
    ((∀ x ∈ Icc c b, g x = actualMixedBand L q K f a l b x) →
      ∀ x ∈ Icc c b, mixedValue L q K f x = actualMixedBand L q K f a l b x) ∧
    ((∀ x ∈ Icc c b, g x = actualWaiting L q K f a b x) →
      ∀ x ∈ Icc c b, mixedValue L q K f x = actualWaiting L q K f a b x) := by
  sorry

end AvramDividend.Penalty2015
