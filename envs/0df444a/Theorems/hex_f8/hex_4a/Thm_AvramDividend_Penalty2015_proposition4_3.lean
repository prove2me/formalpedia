-- Prove2me | Theorems.hex_f8.hex_4a.Thm_AvramDividend_Penalty2015_proposition4_3
-- name    : AvramDividend.Penalty2015.proposition4_3
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:14:45.011738+00:00
-- url     : https://prove2.me/theorems/f84a6b21-c11c-5f07-91c3-6aef2d1d052b
-- title:
--   Proposition 4.3 (Minimal local and global stochastic supersolutions)
-- statement:
--   The optimal value is itself a stochastic supersolution on the nonnegative half-line and is dominated there by every stochastic supersolution. On a finite reserve interval the same minimality holds for local supersolutions agreeing with the optimal value below its lower endpoint and at its upper endpoint, and also at the lower endpoint under unbounded variation.
--
--   Use the corrected inclusive ruin-clock convention and the prescribed terminal penalty at actual ruin.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Proposition 4.3.

import Definitions.hex_f6.hex_5e.Def_AvramDividend_Penalty2015_ControlledVerification
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem proposition4_3 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
 :
    let v := optimalValue L .through q K w
    IsLocalSupersolution L q K w v (Ici 0) ∧
    (∀ g : ℝ → ℝ, IsLocalSupersolution L q K w g (Ici 0) →
      ∀ x ≥ 0, v x ≤ g x) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b →
      IsLocalSupersolution L q K w v (Icc a b) ∧
      ∀ g : ℝ → ℝ, IsLocalSupersolution L q K w g (Icc a b) →
        (∀ x ∈ Ico 0 a, g x = v x) → g b = v b →
        (¬ L.BoundedVariation → g a = v a) →
        ∀ x ≤ b, v x ≤ g x := by
  sorry

end AvramDividend.Penalty2015
