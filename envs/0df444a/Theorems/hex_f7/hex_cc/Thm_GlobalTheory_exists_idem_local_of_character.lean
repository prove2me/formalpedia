-- Prove2me | Theorems.hex_f7.hex_cc.Thm_GlobalTheory_exists_idem_local_of_character
-- name    : GlobalTheory.exists_idem_local_of_character
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:25:30.839012+00:00
-- url     : https://prove2.me/theorems/f7cccef1-76e5-55af-841b-6f796cf8b310
-- title:
--   Global Theory: exists idem local of character
-- statement:
--   The Global Theory construction uses the exists idem local of character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentLocalOfCharacter.lean#L7-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentLocalOfCharacter.lean#L7-L38

import Mathlib
import Definitions.hex_81.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentLocalOfCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
universe u
open GlobalTheory

theorem GlobalTheory.exists_idem_local_of_character :
    ∀ (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A] [FiniteDimensional k A]
      (φ : A →ₐ[k] k), ∃ e : A, IsIdempotentElem e ∧ φ e = 1 ∧
        ∀ a, φ a = 0 → IsNilpotent (e * a) := by sorry
