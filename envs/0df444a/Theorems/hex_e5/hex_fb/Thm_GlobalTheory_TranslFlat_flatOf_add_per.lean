-- Prove2me | Theorems.hex_e5.hex_fb.Thm_GlobalTheory_TranslFlat_flatOf_add_per
-- name    : GlobalTheory.TranslFlat.flatOf_add_per
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:48:02.137555+00:00
-- url     : https://prove2.me/theorems/e5fb9cc8-2772-4be6-8baf-9946d80d419a
-- title:
--   Transl Flat: flat Of add per
-- statement:
--   The Transl Flat construction uses the flat Of add per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationPreservesFlatForm.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationPreservesFlatForm.lean#L30-L44

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TranslFlat
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.TranslFlat.flatOf_add_per (τ : Matrix (Fin g) (Fin g) ℂ) (h : IsUnit (τ.map Complex.im).det)
    (z : Fin g → ℂ) (x : Fl g) : flatOf τ (z + per τ x) = flatOf τ z + x := by sorry
