-- Prove2me | Theorems.hex_dc.hex_59.Thm_GlobalTheory_LatMeasurable_measurable_indicator_of_eqOn
-- name    : GlobalTheory.LatMeasurable.measurable_indicator_of_eqOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:35:09.689125+00:00
-- url     : https://prove2.me/theorems/dc590d8b-51c7-4871-8e08-4453bbf49059
-- title:
--   Lat Measurable: measurable indicator of eq On
-- statement:
--   The Lat Measurable construction uses the measurable indicator of eq On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableTranslatedLatticeFunctions.lean#L186-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableTranslatedLatticeFunctions.lean#L186-L193

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_33.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDualStatement
import Definitions.hex_44.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableTranslatedLatticeFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatMeasurable
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
variable {E j}

theorem GlobalTheory.LatMeasurable.measurable_indicator_of_eqOn {f f' : MatInf E j → ENNReal} (hf' : Measurable f')
    (h : ∀ g, 0 < detNorm E j g → f g = f' g) :
    Measurable fun g : MatInf E j => {g | 0 < detNorm E j g}.indicator f g := by sorry
