-- Prove2me | Theorems.hex_f8.hex_de.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_mir_mul
-- name    : PositivityTheory.jumpWindows.LatticeLastEntry.mir_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:28:05.613136+00:00
-- url     : https://prove2.me/theorems/f8de4e4b-a284-5857-8727-13ca4f27a22e
-- title:
--   Lattice Last Entry: mir mul
-- statement:
--   The Lattice Last Entry construction uses the mir mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L177-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L177-L215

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
variable {F : Type} [Field F] {a m : ℕ}

theorem PositivityTheory.jumpWindows.LatticeLastEntry.mir_mul (hk : m + 1 < a) (h : GL (Fin a) F) (hh : GlobalTheory (m + 1) h) (hξ : rowOf hk h (t0 hk) ≠ 0) :
    Mir m (h * (sM hk (rowOf hk h))⁻¹) := by sorry
