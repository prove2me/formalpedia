-- Prove2me | Theorems.hex_ec.hex_b3.Thm_GlobalTheory_JumpSets_realPlace_etaSize_lt_size
-- name    : GlobalTheory.JumpSets.realPlace_etaSize_lt_size
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:27:12.708696+00:00
-- url     : https://prove2.me/theorems/ecb39642-fcf3-5340-b9d1-005f78975315
-- title:
--   Jump Sets: real Place eta Size lt size
-- statement:
--   The Jump Sets construction uses the real Place eta Size lt size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L402-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean#L402-L406

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
variable {L : SizeData₂ D} {j : ℕ} {ρ : D.what₂.Tau}

theorem GlobalTheory.JumpSets.realPlace_etaSize_lt_size (F : JFacts L j ρ) : L.etaSz < ((sz D j ρ : ℚ) : ℝ) := by sorry
