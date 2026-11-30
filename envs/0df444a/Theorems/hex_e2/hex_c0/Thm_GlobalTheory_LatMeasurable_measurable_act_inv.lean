-- Prove2me | Theorems.hex_e2.hex_c0.Thm_GlobalTheory_LatMeasurable_measurable_act_inv
-- name    : GlobalTheory.LatMeasurable.measurable_act_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:26:28.003286+00:00
-- url     : https://prove2.me/theorems/e2c020d1-eb61-584f-87b7-98deb0d9f643
-- title:
--   Lat Measurable: measurable act inv
-- statement:
--   The Lat Measurable construction uses the measurable act inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableTranslatedLatticeFunctions.lean#L164-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableTranslatedLatticeFunctions.lean#L164-L177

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

theorem GlobalTheory.LatMeasurable.measurable_act_inv (x : VecInf E j) :
    Measurable fun g : MatInf E j => act (fun w => (Matrix.of (g w))⁻¹) x := by sorry
