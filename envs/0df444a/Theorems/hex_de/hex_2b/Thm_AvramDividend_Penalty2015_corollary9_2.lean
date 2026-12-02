-- Prove2me | Theorems.hex_de.hex_2b.Thm_AvramDividend_Penalty2015_corollary9_2
-- name    : AvramDividend.Penalty2015.corollary9_2
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:23:12.844768+00:00
-- url     : https://prove2.me/theorems/de2b8704-5c79-5038-81d9-1cfccfd4022f
-- title:
--   Corollary 9.2 (Unimodality and lump-sum strategy)
-- statement:
--   Unimodality of the band gain implies global optimality of the selected single band. With no fixed charge, a nonincreasing reflection gain implies optimality of the zero-level lump-sum policy.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Corollary 9.2.

import Definitions.hex_0d.hex_e3.Def_AvramDividend_Penalty2015_BandOptimisation
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem corollary9_2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (l b : ℝ) (hb : IsLastBand K 0 W (gerberFunction L q W w) l b) :
    let F := gerberFunction L q W w
    (UnimodalGain (bandGain K W F l) l →
      ∀ x ≥ 0, actualBandValue L q K w l b x = optimalValue L .through q K w x) ∧
    (K = 0 → AntitoneOn (fun x => bandGain 0 W F x x) (Ici 0) →
      ∀ x ≥ 0, actualBandValue L q 0 w 0 0 x = optimalValue L .through q 0 w x) := by
  sorry

end AvramDividend.Penalty2015
