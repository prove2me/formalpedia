-- Prove2me | Theorems.hex_e6.hex_af.Thm_SheetDecomposition_val_le_of_mem_span
-- name    : SheetDecomposition.val_le_of_mem_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:18:09.496064+00:00
-- url     : https://prove2.me/theorems/e6af6e51-ef44-5c31-9b0d-e09ada0ae748
-- title:
--   Sheet Decomposition: val le of mem span
-- statement:
--   The Sheet Decomposition construction uses the val le of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkA.lean#L142-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkA.lean#L142-L152

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_e4.hex_8c.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibLinkA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open GlobalTheory.CompanionTheory.Ar
variable {Ω₃ : Type} [Field Ω₃] (O : ValuationSubring Ω₃)

theorem SheetDecomposition.val_le_of_mem_span {Ω : Type} [Field Ω] (i : Ω →+* Ω₃) (R : Subring Ω) (hR : ∀ a ∈ R, i a ∈ O) {S : Set Ω}
    {γ : O.ValueGroup} (hS : ∀ s ∈ S, O.valuation (i s) ≤ γ) {x : Ω} (hx : x ∈ Submodule.span R S) :
    O.valuation (i x) ≤ γ := by sorry
