-- Prove2me | Theorems.hex_e0.hex_1a.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free_away
-- name    : GlobalTheory.GenericFreeness.HasBasisAway.free_away
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:46:32.485081+00:00
-- url     : https://prove2.me/theorems/e01a66f1-4914-508c-9906-5514889e0840
-- title:
--   Has Basis Away: free away
-- statement:
--   The Has Basis Away construction uses the free away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L173-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L173-L176

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {X : Type*} [AddCommGroup X] [Module R X]

theorem GlobalTheory.GenericFreeness.HasBasisAway.free_away {a : R} (h : HasBasisAway a (⊥ : Submodule R M) ⊤) :
    Module.Free (Localization.Away a) (LocalizedModule.Away a M) := by sorry
