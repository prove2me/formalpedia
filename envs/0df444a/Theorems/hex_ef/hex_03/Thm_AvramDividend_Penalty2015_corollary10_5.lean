-- Prove2me | Theorems.hex_ef.hex_03.Thm_AvramDividend_Penalty2015_corollary10_5
-- name    : AvramDividend.Penalty2015.corollary10_5
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:25:15.345729+00:00
-- url     : https://prove2.me/theorems/ef03ad2f-e419-51f0-a107-2441c7cf3a21
-- title:
--   Corollary 10.5 (Two-band optimality and local value)
-- statement:
--   The first failed complete-monotonicity test triggers the second band, whose value is the recursively updated profile. The two-band policy is locally optimal up to its upper level and is globally optimal precisely when the second test passes.
--
--   The multi-band feedback rule includes the finite accumulation boundaries of completed runs.
--
--   The corrected two-band criterion requires the original mixed-reward condition explicitly. The second stage is indexed by its actual starting level.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Corollary 10.5.

import Definitions.hex_a0.hex_50.Def_AvramDividend_Penalty2015_RecursiveBands
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015
open _root_.AvramDividend.Classical

theorem corollary10_5 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (l b : ℝ) (hb : IsLastBand K 0 W (gerberFunction L q W w) l b)
    (S : BandStage)
    (hsep : IsMixedReward L q W
      (shiftPayoff b (bandProfile K W (gerberFunction L q W w) w l b)))
    (hS : IsNextStage L q K W b (bandProfile K W (gerberFunction L q W w) w l b) S) :
    let v := bandProfile K W (gerberFunction L q W w) w l b
    let R : BandRecursion :=
      ⟨{0, S.start}, fun i => if i = 0 then ⟨0, l, b, v⟩ else S⟩
    ¬ CompletelyMonotoneAbove (phi L q) (residualTransform L q b v) ∧
    (∀ x ≥ 0, ∃ D : ℝ≥0 → Ω → ℝ, IsMultiBandPolicy L q K x R D ∧
      policyValue L .through q K x w D = S.profile x) ∧
    (∀ x ∈ Icc 0 S.upper, optimalValue L .through q K w x = S.profile x) ∧
    ((∀ x ≥ 0, optimalValue L .through q K w x = S.profile x) ↔
      CompletelyMonotoneAbove (phi L q) (residualTransform L q S.upper S.profile)) := by
  sorry

end AvramDividend.Penalty2015
