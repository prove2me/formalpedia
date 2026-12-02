-- Prove2me | Theorems.hex_fe.hex_a9.Thm_AvramDividend_Penalty2015_theorem9_1
-- name    : AvramDividend.Penalty2015.theorem9_1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:23:00.524167+00:00
-- url     : https://prove2.me/theorems/fea9d8e3-ae4e-5657-a010-2188eaff4544
-- title:
--   Theorem 9.1 (Single-band optimality criterion)
-- statement:
--   The first selected band is globally optimal precisely when the discounted generator above the upper level is nonpositive, or equivalently its negative Laplace transform is completely monotone. A nonincreasing gain above that level suffices.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Theorem 9.1.

import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem theorem9_1 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (l b : ℝ) (hb : IsLastBand K 0 W (gerberFunction L q W w) l b) :
    let F := gerberFunction L q W w
    let v := bandProfile K W F w l b
    let opt := ∀ x ≥ 0, actualBandValue L q K w l b x = optimalValue L .through q K w x
    (opt ↔ ∀ y > 0, bandResidual L q b v y ≤ 0) ∧
    (opt ↔ CompletelyMonotoneAbove (phi L q) (residualTransform L q b v)) ∧
    (AntitoneOn (bandGain K W F l) (Ioi b) → opt) := by
  sorry

end AvramDividend.Penalty2015
