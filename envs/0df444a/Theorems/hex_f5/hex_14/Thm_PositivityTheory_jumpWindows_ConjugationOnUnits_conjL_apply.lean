-- Prove2me | Theorems.hex_f5.hex_14.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_conjL_apply
-- name    : PositivityTheory.jumpWindows.ConjugationOnUnits.conjL_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:48:55.160236+00:00
-- url     : https://prove2.me/theorems/f514d2b1-40a5-5596-a70d-2cee9cb7dc57
-- title:
--   Conjugation On Units: conj L apply
-- statement:
--   The Conjugation On Units construction uses the conj L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L47-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L47-L47

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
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
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {ι : Type} [Fintype ι] {a : ℕ}

theorem PositivityTheory.jumpWindows.ConjugationOnUnits.conjL_apply (A B Z : LieI ι a) : conjL A B Z = mulI A (mulI Z B) := by sorry
