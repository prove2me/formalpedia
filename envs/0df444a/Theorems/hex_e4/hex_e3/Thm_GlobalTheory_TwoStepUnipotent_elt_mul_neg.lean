-- Prove2me | Theorems.hex_e4.hex_e3.Thm_GlobalTheory_TwoStepUnipotent_elt_mul_neg
-- name    : GlobalTheory.TwoStepUnipotent.elt_mul_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T21:16:24.23562+00:00
-- url     : https://prove2.me/theorems/e4e33e22-082b-4b58-9b9c-50a189c40e07
-- title:
--   Two Step Unipotent: elt mul neg
-- statement:
--   The Two Step Unipotent construction uses the elt mul neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/TwoStepUnipotentCompactModSubring.lean#L106-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/TwoStepUnipotentCompactModSubring.lean#L106-L112

import Mathlib
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory GlobalTheory.TwoStepUnipotent
variable {S : Type} [Ring S] (st : S →+ S) (e₁ e₃ h : S)
variable {st e₁ e₃ h}

theorem GlobalTheory.TwoStepUnipotent.elt_mul_neg (hm : ∀ x y, st (x * y) = st y * st x) (hi : ∀ x, st (st x) = x)
    (hs : st e₁ = e₃) (h31 : e₃ * e₁ = 0) (hh : h + h = 1) (hc : ∀ x, h * x = x * h)
    {b w : S} (hb : e₃ * b = 0 ∧ b * e₃ = b) (hw : e₁ * w = w ∧ w * e₃ = w) :
    elt st h b w * elt st h (-b) (-w) = 1 := by sorry
