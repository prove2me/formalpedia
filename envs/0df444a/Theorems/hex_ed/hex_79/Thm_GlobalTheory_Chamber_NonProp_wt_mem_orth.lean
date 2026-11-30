-- Prove2me | Theorems.hex_ed.hex_79.Thm_GlobalTheory_Chamber_NonProp_wt_mem_orth
-- name    : GlobalTheory.Chamber.NonProp.wt_mem_orth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:58:01.056929+00:00
-- url     : https://prove2.me/theorems/ed79f735-0494-4dda-99b0-acc62b2c97c9
-- title:
--   Non Prop: wt mem orth
-- statement:
--   The Non Prop construction uses the wt mem orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RootsWeightsPairwiseIndependent.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RootsWeightsPairwiseIndependent.lean#L11-L12

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_0e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootsWeightsPairwiseIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.NonProp
variable {k : ℕ}

theorem GlobalTheory.Chamber.NonProp.wt_mem_orth (T : Finset (SV k)) (u : SV k) : wt T u ∈ (aP T)ᗮ := by sorry
