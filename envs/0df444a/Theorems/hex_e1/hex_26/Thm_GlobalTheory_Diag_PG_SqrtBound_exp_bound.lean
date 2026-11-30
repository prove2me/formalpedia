-- Prove2me | Theorems.hex_e1.hex_26.Thm_GlobalTheory_Diag_PG_SqrtBound_exp_bound
-- name    : GlobalTheory.Diag.PG.SqrtBound.exp_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:38:09.075461+00:00
-- url     : https://prove2.me/theorems/e12683c6-6842-5d5c-9300-b0ad5d127d39
-- title:
--   Sqrt Bound: exp bound
-- statement:
--   The Sqrt Bound construction uses the exp bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalRankNumberBoundsSizeComparisons.lean#L27-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalRankNumberBoundsSizeComparisons.lean#L27-L46

import Mathlib
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_3e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsSizeComparisons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Diag.PG Filter
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.SqrtBound

theorem GlobalTheory.Diag.PG.SqrtBound.exp_bound {eps A x K : ℝ} (heps : 0 < eps) (hA : 0 < A) (hx : 1 ≤ x)
    (ht2 : 2 ≤ x ^ (eps / 4)) (htK : K ≤ x ^ (eps / 4)) (hK : |Real.log A| + 40 / eps ≤ K) :
    A * x ^ 10 * Real.exp (x ^ (eps / 2)) ≤ Real.exp (x ^ eps / 2) := by sorry
