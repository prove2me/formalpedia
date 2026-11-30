-- Prove2me | Theorems.hex_df.hex_49.Thm_GlobalTheory_ThetaTranslateLocal_add_zero_of_add
-- name    : GlobalTheory.ThetaTranslateLocal.add_zero_of_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:38:17.62523+00:00
-- url     : https://prove2.me/theorems/df490ee9-0a10-576c-acfd-f2099870de88
-- title:
--   Theta Translate Local: add zero of add
-- statement:
--   The Theta Translate Local construction uses the add zero of add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFactorTrivializationExists.lean#L162-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFactorTrivializationExists.lean#L162-L173

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithmStatement
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalFormStatement
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinearStatement
import Definitions.hex_8c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorTrivializationExists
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
open GlobalTheory GlobalTheory.ThetaTranslateLocal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.ThetaTranslateLocal.add_zero_of_add {M : Submodule ℤ (Fl g)} {U : Set E} {s : Fl g → E → ℂ}
    (hs : ∀ l ∈ M, ∀ l' ∈ M, ∀ b ∈ U, s (l + l') b = s l b + s l' b) :
    ∀ l ∈ M, ∀ b ∈ U, s ((-1 : ℤ) • l) b = -s l b := by sorry
