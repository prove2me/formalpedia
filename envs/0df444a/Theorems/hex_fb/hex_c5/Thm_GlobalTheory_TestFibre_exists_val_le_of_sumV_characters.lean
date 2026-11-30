-- Prove2me | Theorems.hex_fb.hex_c5.Thm_GlobalTheory_TestFibre_exists_val_le_of_sumV_characters
-- name    : GlobalTheory.TestFibre.exists_val_le_of_sumV_characters
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:12:07.116004+00:00
-- url     : https://prove2.me/theorems/fbc56248-2c0f-549f-a745-720b69f62acb
-- title:
--   Test Fibre: exists val le of sum V characters
-- statement:
--   The Test Fibre construction uses the exists val le of sum V characters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsValLeOfValuedSumAgainstCharacters.lean#L7-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsValLeOfValuedSumAgainstCharacters.lean#L7-L57

import Mathlib
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_82.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValLeOfValuedSumAgainstCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UT
open GlobalTheory GlobalTheory.TestFibre

theorem GlobalTheory.TestFibre.exists_val_le_of_sumV_characters : ∀ (F : Type) [Field F] (v : AddValuation F (WithTop ℚ)) (X T : Type) [Fintype T] (χ : T → X → F) (cf : X → F) (ζ w : T → F) (α : X) (q : ℚ), (∀ t, SumV v (fun β => χ t β * cf β) (ζ t * w t)) → (∀ t, v (ζ t) = 0) → (∀ t β, v (χ t β) = 0) → v ((Fintype.card T : ℕ) : F) = 0 → v (cf α) = (q : WithTop ℚ) → (∀ β, β ≠ α → ∑ t, (χ t α)⁻¹ * χ t β = 0 ∨ (q : WithTop ℚ) < v (cf β)) → ∃ t, v (w t) ≤ (q : WithTop ℚ) := by sorry
