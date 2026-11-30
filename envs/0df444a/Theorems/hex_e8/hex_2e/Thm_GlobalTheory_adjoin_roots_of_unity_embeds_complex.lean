-- Prove2me | Theorems.hex_e8.hex_2e.Thm_GlobalTheory_adjoin_roots_of_unity_embeds_complex
-- name    : GlobalTheory.adjoin_roots_of_unity_embeds_complex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:02:55.469099+00:00
-- url     : https://prove2.me/theorems/e82e75ad-1652-4728-b6ca-1c2b3a39d1d1
-- title:
--   Global Theory: adjoin roots of unity embeds complex
-- statement:
--   The Global Theory construction uses the adjoin roots of unity embeds complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubfieldAdjoinRootsOfUnityEmbeddingComplex.lean#L5-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubfieldAdjoinRootsOfUnityEmbeddingComplex.lean#L5-L25

import Mathlib
import Definitions.hex_a9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubfieldAdjoinRootsOfUnityEmbeddingComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.adjoin_roots_of_unity_embeds_complex {L0 K : Type} [Field L0] [Field K] (s : L0 →+* K)
    (t : L0 →+* ℂ) (Z : Set K) (hZ : ∀ z ∈ Z, ∃ n : ℕ, 0 < n ∧ z ^ n = 1) :
    ∃ (E : Subfield K) (j : E →+* ℂ), (∀ x, s x ∈ E) ∧ Z ⊆ E ∧
      ∀ x (hx : s x ∈ E), j ⟨s x, hx⟩ = t x := by sorry
