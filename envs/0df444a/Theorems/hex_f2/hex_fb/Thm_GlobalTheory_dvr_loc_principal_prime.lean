-- Prove2me | Theorems.hex_f2.hex_fb.Thm_GlobalTheory_dvr_loc_principal_prime
-- name    : GlobalTheory.dvr_loc_principal_prime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T22:16:23.1286+00:00
-- url     : https://prove2.me/theorems/f2fbbca5-3b6a-4ff0-bafe-b868375cc933
-- title:
--   Global Theory: dvr loc principal prime
-- statement:
--   The Global Theory construction uses the dvr loc principal prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrLocPrincipalPrime.lean#L7-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrLocPrincipalPrime.lean#L7-L59

import Mathlib
import Definitions.hex_00.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrLocPrincipalPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory

theorem GlobalTheory.dvr_loc_principal_prime : ∀ {L : Type} [Field L] (A : Subring L) (t : A), IsNoetherianRing A → (t : L) ≠ 0 →
    (Ideal.span {t}).IsPrime → (∀ f : L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ f * b = a) →
    ∃ (V : ValuationSubring L) (hA : ∀ a ∈ A, a ∈ V),
      IsDiscreteValuationRing V ∧ Irreducible (⟨t, hA _ t.2⟩ : V) ∧
      (∀ s : A, s ∉ Ideal.span {t} → IsUnit (⟨s, hA _ s.2⟩ : V)) ∧
      (∀ f : V, ∃ a s : A, s ∉ Ideal.span {t} ∧ (f : L) * s = a) ∧
      (A.subtype.codRestrict V fun a => hA _ a.2).EssFiniteType := by sorry
