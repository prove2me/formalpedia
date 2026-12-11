-- Prove2me | Theorems.hex_f4.hex_2f.Thm_Mata2024_lemma3_6
-- name    : Mata2024.lemma3_6
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:20:59.496875+00:00
-- url     : https://prove2.me/theorems/f42fb629-c3b4-56db-a055-11a2a259f6bf
-- title:
--   Lemma 3.6: concavity and regularity of selected value
-- statement:
--   The selected value is concave on the real line, has incremental slopes between one and injection cost, and admits the first-derivative and, in unbounded variation, second-density regularity required for verification.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Lemma 3.6.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem lemma3_6 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M) :
  let f := (fun x => barrierValue M q r β (candidate M (q+r) r β w) x w);
    ConcaveOn ℝ univ f ∧ Slopes f β ∧
    ∃ d e : ℝ → ℝ, Cline1 f d ∧ (¬ BV M → Cline2 f d e) ∧
      (∀ x > 0, 1 ≤ d x ∧ d x ≤ β) := by
  sorry

end Mata2024
