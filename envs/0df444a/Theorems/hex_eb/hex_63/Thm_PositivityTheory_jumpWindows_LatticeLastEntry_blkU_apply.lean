-- Prove2me | Theorems.hex_eb.hex_63.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_blkU_apply
-- name    : PositivityTheory.jumpWindows.LatticeLastEntry.blkU_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:31:11.108254+00:00
-- url     : https://prove2.me/theorems/eb63ad03-d7bd-5d5a-a340-31add6c19088
-- title:
--   Lattice Last Entry: blk U apply
-- statement:
--   The Lattice Last Entry construction uses the blk U apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L53-L66

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_30.hex_14.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LatticeLastEntry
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
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.LatticeLastEntry
open ValuativeRel
variable {R : Type} [CommRing R] {a m : ℕ}

theorem PositivityTheory.jumpWindows.LatticeLastEntry.blkU_apply {r k : ℕ} (y : UnipotentBlockColumnIndex a r k → R) (t : UnipotentBlockColumnIndex a r k) : (blkU y).val t.1.1 t.1.2 = y t := by sorry
