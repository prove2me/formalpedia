-- Prove2me | Theorems.hex_f2.hex_7d.Thm_AvramDividend_Penalty2015_theorem12_1
-- name    : AvramDividend.Penalty2015.theorem12_1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:24:25.373731+00:00
-- url     : https://prove2.me/theorems/f27d78f9-cbf9-5f36-bab7-1910655717a5
-- title:
--   Theorem 12.1 (Existence and uniqueness of the stochastic HJB solution)
-- statement:
--   The optimal value is a stochastic HJB solution satisfying the endpoint regularity condition (12.1), and every stochastic solution with that regularity agrees with it.
--
--   This is the corrected stochastic formulation with the independent zero-reflection boundary condition.
--
--   Uniqueness uses the associated-policy construction to establish the policy-subsolution premise of the corrected comparison principle.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Theorem 12.1.

import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem theorem12_1 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w) :
    let v := optimalValue L .through q K w
    IsStochasticSolution L q K w v ∧ HJBRegularity K v ∧
    ∀ g : ℝ → ℝ, IsStochasticSolution L q K w g → HJBRegularity K g → g = v := by
  sorry

end AvramDividend.Penalty2015
