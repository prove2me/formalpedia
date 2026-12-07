-- Prove2me | Theorems.hex_f3.hex_a5.Thm_GlobalTheory_CharInvAtZero_eq_of_eq_zero
-- name    : GlobalTheory.CharInvAtZero.eq_of_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:52:01.789057+00:00
-- url     : https://prove2.me/theorems/f3a54aea-38e1-5b8d-b776-35b99b118303
-- title:
--   Char Inv At Zero: eq of eq zero
-- statement:
--   The Char Inv At Zero construction uses the eq of eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFunctionalDependsOnValueAtZero.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFunctionalDependsOnValueAtZero.lean#L7-L16

import Mathlib
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_f7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalRestrict
import Definitions.hex_b0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionalDependsOnValueAtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CharInvAtZero

theorem GlobalTheory.CharInvAtZero.eq_of_eq_zero : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (ℓ : SchwartzMap Y ℂ →L[ℂ] ℂ),
    (∀ L : Y →ₗ[ℝ] ℝ, ∀ f g : SchwartzMap Y ℂ, ⇑g = (fun x => GlobalTheory.ArchSch.ech (L x) * f x) → ℓ g = ℓ f) →
    ∀ f g : SchwartzMap Y ℂ, f 0 = g 0 → ℓ f = ℓ g := by sorry
