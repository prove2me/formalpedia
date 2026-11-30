-- Prove2me | Theorems.hex_e0.hex_a1.Thm_GlobalTheory_KZ_SiegelModel_siegel_eq
-- name    : GlobalTheory.KZ.SiegelModel.siegel_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:34:48.363936+00:00
-- url     : https://prove2.me/theorems/e0a194fa-4742-5910-9070-85bc38833423
-- title:
--   Siegel Model: siegel eq
-- statement:
--   The Siegel Model construction uses the siegel eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/SiegelNeZeroIff.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/SiegelNeZeroIff.lean#L52-L57

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.SiegelModel
open GlobalTheory.Sieg GlobalTheory.Sieg.Model
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (T : Tower Ω ε)

theorem GlobalTheory.KZ.SiegelModel.siegel_eq {c : ℕ} {x : Fin 2 → ℚ} {f : T.K} (hf : T.an f = ((sgC c x : ℂ → ℂ) : Mero)) :
    siegel T c x = f := by sorry
