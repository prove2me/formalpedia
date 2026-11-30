-- Prove2me | Theorems.hex_f0.hex_e0.Thm_PositivityTheory_jumpWindows_LieAlgebraAction_lm_inv_mul
-- name    : PositivityTheory.jumpWindows.LieAlgebraAction.lm_inv_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:31:04.622131+00:00
-- url     : https://prove2.me/theorems/f0e0c363-7300-5679-83de-3eddc83e6480
-- title:
--   Lie Algebra Action: lm inv mul
-- statement:
--   The Lie Algebra Action construction uses the lm inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LieAlgebraAction.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LieAlgebraAction.lean#L45-L48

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

theorem PositivityTheory.jumpWindows.LieAlgebraAction.lm_inv_mul {M : LieI ι a} (hM : IsUnit (Matrix.of M)) (Z : LieI ι a) : lm (invL M) (lm M Z) = Z := by sorry
