-- Prove2me | Theorems.hex_f7.hex_63.Thm_GlobalTheory_localAlg_frob_fixed_isField_and_pth_roots
-- name    : GlobalTheory.localAlg_frob_fixed_isField_and_pth_roots
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:24.417796+00:00
-- url     : https://prove2.me/theorems/f7634a1a-60b6-40f1-8f93-30fbe3cca931
-- title:
--   Global Theory: local Alg frob fixed is Field and pth roots
-- statement:
--   The Global Theory construction uses the local Alg frob fixed is Field and pth roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsFieldAndPthRootsOfLocalAlgFrobeniusFixed.lean#L5-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsFieldAndPthRootsOfLocalAlgFrobeniusFixed.lean#L5-L58

import Mathlib
import Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsFieldAndPthRootsOfLocalAlgFrobeniusFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.localAlg_frob_fixed_isField_and_pth_roots :
    ∀ (p : ℕ) [Fact p.Prime] (k A : Type) [Field k] [CharP k p] [CommRing A] [Algebra k A] [IsLocalRing A]
  (T : Finset A) (f : ℕ), 0 < f → Algebra.adjoin k (T : Set A) = ⊤ → (∀ t ∈ T, t ^ p ^ f = t) →
  IsField A ∧ ∀ (y : A) (a : k), y ^ p = algebraMap k A a → ∃ b : k, y = algebraMap k A b := by sorry
