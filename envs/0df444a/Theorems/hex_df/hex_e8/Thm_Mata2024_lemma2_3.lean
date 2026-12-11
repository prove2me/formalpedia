-- Prove2me | Theorems.hex_df.hex_e8.Thm_Mata2024_lemma2_3
-- name    : Mata2024.lemma2_3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:16:57.134422+00:00
-- url     : https://prove2.me/theorems/dfe80551-a211-5448-b27f-16816a7721ea
-- title:
--   Lemma 2.3: continuity of the candidate criterion
-- statement:
--   The barrier criterion is right-continuous at every nonnegative barrier, and continuous on the nonnegative half-line when zero is regular for the negative half-line.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Lemma 2.3 and Appendix A.1.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem lemma2_3 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) :
  (∀ b ≥ 0, ContinuousWithinAt (g M (q+r) r β w) (Ici b) b) ∧
    (downRegular M → ContinuousOn (g M (q+r) r β w) (Ici 0)) := by
  sorry

end Mata2024
