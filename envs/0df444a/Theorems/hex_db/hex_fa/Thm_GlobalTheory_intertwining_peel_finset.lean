-- Prove2me | Theorems.hex_db.hex_fa.Thm_GlobalTheory_intertwining_peel_finset
-- name    : GlobalTheory.intertwining_peel_finset
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:28:09.179423+00:00
-- url     : https://prove2.me/theorems/dbfac930-a4cd-59b1-9355-f9a20f16fb3f
-- title:
--   Global Theory: intertwining peel finset
-- statement:
--   The Global Theory construction uses the intertwining peel finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerNonzeroRestriction.lean#L63-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwinerNonzeroRestriction.lean#L63-L91

import Mathlib
import Definitions.hex_c9.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerNonzeroRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Representation

theorem GlobalTheory.intertwining_peel_finset {H V U Y : Type} [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup U]
    [Module ℂ U] [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ H V)
    (σ : Representation ℂ H U) (θ : Representation ℂ H Y) {ι : Type}
    (E : ι → ρ.IntertwiningMap σ) (S : Subrepresentation ρ)
    (φ : S.toRepresentation.IntertwiningMap θ) (T : Finset ι) :
    ∀ (R : Subrepresentation ρ) (s : S.toSubmodule), (s : V) ∈ R.toSubmodule → φ s ≠ 0 →
      (∀ v ∈ R.toSubmodule, (∀ i ∈ T, E i v = 0) → v = 0) →
      ∃ (S' : Subrepresentation σ) (φ' : S'.toRepresentation.IntertwiningMap θ), φ' ≠ 0 := by sorry
