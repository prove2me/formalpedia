-- Prove2me | Theorems.hex_fc.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_Giv_UClose_neg_log_split
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.UClose.neg_log_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:05:08.624079+00:00
-- url     : https://prove2.me/theorems/fc12e008-647c-4505-9d96-8a4d0213b2be
-- title:
--   UClose: neg log split
-- statement:
--   The UClose construction uses the neg log split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/WeakConvergenceOffZeroSet.lean#L144-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/WeakConvergenceOffZeroSet.lean#L144-L150

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_0f.hex_38.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeakConvergenceOffZeroSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.UClose
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

theorem GlobalTheory.CompanionTheory.Ar.Giv.UClose.neg_log_split {a ε : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    -Real.log a = (1 / 2) * Real.log (1 + ε / a ^ 2) + -Real.log (a ^ 2 + ε) / 2 := by sorry
