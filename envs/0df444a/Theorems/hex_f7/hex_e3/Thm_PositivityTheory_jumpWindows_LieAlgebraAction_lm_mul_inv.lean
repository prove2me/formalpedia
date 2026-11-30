-- Prove2me | Theorems.hex_f7.hex_e3.Thm_PositivityTheory_jumpWindows_LieAlgebraAction_lm_mul_inv
-- name    : PositivityTheory.jumpWindows.LieAlgebraAction.lm_mul_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:30:26.055076+00:00
-- url     : https://prove2.me/theorems/f7e3be63-445c-56d5-98e8-fbd72c168b05
-- title:
--   Lie Algebra Action: lm mul inv
-- statement:
--   The Lie Algebra Action construction uses the lm mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LieAlgebraAction.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LieAlgebraAction.lean#L50-L53

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_db.hex_66.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LieAlgebraAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.LieAlgebraAction
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem PositivityTheory.jumpWindows.LieAlgebraAction.lm_mul_inv {M : LieI ι a} (hM : IsUnit (Matrix.of M)) (Z : LieI ι a) : lm M (lm (invL M) Z) = Z := by sorry
