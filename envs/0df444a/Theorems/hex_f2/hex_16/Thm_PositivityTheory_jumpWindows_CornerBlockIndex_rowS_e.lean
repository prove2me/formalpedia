-- Prove2me | Theorems.hex_f2.hex_16.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_rowS_e
-- name    : PositivityTheory.jumpWindows.CornerBlockIndex.rowS_e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:26:46.41651+00:00
-- url     : https://prove2.me/theorems/f2163237-bec4-5517-9121-f78b3a0b478d
-- title:
--   Corner Block Index: row S e
-- statement:
--   The Corner Block Index construction uses the row S e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/BlockIndexEqCornerIff.lean#L127-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/BlockIndexEqCornerIff.lean#L127-L139

import Definitions.hex_af.hex_8a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_RowS
import Definitions.hex_ae.hex_1f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_BlockIndexEqCornerIff
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.CornerBlockIndex
variable {ι : Type} {a m : ℕ}

theorem PositivityTheory.jumpWindows.CornerBlockIndex.rowS_e (hm : m + 1 < a) :
    rowS hm (e ι hm) = (1 : Matrix (Fin a) (Fin a) (ι → ℂ)) (mm hm) := by sorry
