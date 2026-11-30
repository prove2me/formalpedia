-- Prove2me | Theorems.hex_e1.hex_3d.Thm_GlobalTheory_PsType_aug_avg_zero
-- name    : GlobalTheory.PsType.aug_avg_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:09:37.888499+00:00
-- url     : https://prove2.me/theorems/e13d3c4b-90ad-5c33-964e-71302228cd57
-- title:
--   Ps Type: aug avg zero
-- statement:
--   The Ps Type construction uses the aug avg zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharacterAverageTwistedSpanEqZero.lean#L48-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharacterAverageTwistedSpanEqZero.lean#L48-L123

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_53.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAverageTwistedSpanEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType

theorem GlobalTheory.PsType.aug_avg_zero : ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V]
    [Module ℂ V] (π : Representation ℂ G V), IsSmooth π → ∀ (H : Set G) (θ : G → ℂ), Datum H θ →
    ∀ u ∈ aug π H θ, ∃ R : Finset G, (1 : G) ∈ R ∧ (∀ j ∈ R, j ∈ H) ∧
      ∑ j ∈ R, (θ j)⁻¹ • π j u = 0 := by sorry
