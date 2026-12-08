-- Prove2me | Theorems.hex_f3.hex_46.Thm_Noba2018_Periodic_remark3_2
-- name    : Noba2018.Periodic.remark3_2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:43:14.136886+00:00
-- url     : https://prove2.me/theorems/f346e17c-3b05-5e48-b375-1f7e67a29ccb
-- title:
--   Remark 3.2: completely monotone scale decomposition and classical minimiser
-- statement:
--   Under the existing complete-monotone density predicate both scale functions have finite exponential-mixture decompositions and are smooth on positive reserves. The third derivative is strictly positive, and the second derivative changes sign about the finite classical minimum.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Remark 3.2(1)–(2).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem remark3_2 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    (∃ μ : Measure ℝ, ScaleMixture L q W μ) ∧
    (∃ μ : Measure ℝ, ScaleMixture L (q+r) V μ) ∧
    ContDiffOn ℝ ⊤ W (Ioi 0) ∧ ContDiffOn ℝ ⊤ V (Ioi 0) ∧
    derivZeroPlus W = rightSlopeZero W ∧
    (∀ x > 0, 0 < iteratedDeriv 3 W x) ∧
    cstar W < ⊤ ∧
    (∀ x, 0 < x → x < classicalBarrier W → iteratedDeriv 2 W x < 0) ∧
    (∀ x > classicalBarrier W, 0 < iteratedDeriv 2 W x) := by
  sorry

end Noba2018.Periodic
