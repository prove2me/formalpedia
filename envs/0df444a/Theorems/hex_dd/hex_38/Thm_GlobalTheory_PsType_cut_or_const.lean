-- Prove2me | Theorems.hex_dd.hex_38.Thm_GlobalTheory_PsType_cut_or_const
-- name    : GlobalTheory.PsType.cut_or_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:25:48.822686+00:00
-- url     : https://prove2.me/theorems/dd38d81f-6ce6-50ba-952c-1b1cbd756b2b
-- title:
--   Ps Type: cut or const
-- statement:
--   The Ps Type construction uses the cut or const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrderedCharacterFamilySplitsOrConstantOnUnits.lean#L14-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrderedCharacterFamilySplitsOrConstantOnUnits.lean#L14-L42

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_58.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrderedCharacterFamilySplitsOrConstantOnUnits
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

theorem GlobalTheory.PsType.cut_or_const : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ), Ordered ψ → (∃ r : ℕ, 0 < r ∧ r < n ∧ Cut ψ r) ∨ ∃ χ : kˣ →* ℂˣ, ((∀ i, IsSmoothChar (ψ i)) → IsSmoothChar χ) ∧ Agree ψ (fun _ => χ) := by sorry
