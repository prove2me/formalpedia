-- Prove2me | Theorems.hex_e3.hex_fd.Thm_GlobalTheory_Mean4O_locallyIntegrableOn_of_log_bound
-- name    : GlobalTheory.Mean4O.locallyIntegrableOn_of_log_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:45:22.109231+00:00
-- url     : https://prove2.me/theorems/e3fda8a5-f954-54d4-b33d-0398a9738aa1
-- title:
--   Mean4 O: locally Integrable On of log bound
-- statement:
--   The Mean4 O construction uses the locally Integrable On of log bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBoundedLocallyIntegrable.lean#L11-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBoundedLocallyIntegrable.lean#L11-L50

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_86.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBoundedLocallyIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open scoped ContDiff
open GlobalTheory GlobalTheory.Mean4O

theorem GlobalTheory.Mean4O.locallyIntegrableOn_of_log_bound (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (Z : Set X)
    (r : X → ℝ) (Om : LocPot X) (h : IsBd A Z r Om) (u : X → ℝ) (C : ℝ) (hu : A.SmoothOn Zᶜ u)
    (hb : ∀ x, x ∉ Z → |u x| ≤ C * Real.log (r x)) (j : Fin A.n) :
    MeasureTheory.LocallyIntegrableOn (u ∘ (A.chart j).symm) (A.chart j).target MeasureTheory.volume := by sorry
