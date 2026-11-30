-- Prove2me | Theorems.hex_e7.hex_f0.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionSign_sq
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.completionSign_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:08:49.601291+00:00
-- url     : https://prove2.me/theorems/e7f0dcba-2fc4-532d-a66e-a7777c37ffb7
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: completion Sign sq
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the completion Sign sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L381-L393
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L381-L393

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.completionSign_sq
    (data₁ data₂ : LowerCompletionData p d T)
    (hxi₁ : ∀ i < T, data₁.xi i = 1 ∨ data₁.xi i = -1)
    (hxi₂ : ∀ i < T, data₂.xi i = 1 ∨ data₂.xi i = -1)
    (k : Fin d) : (completionSign data₁ data₂ k) ^ (2 : ℕ) = 1 := by sorry
