-- Prove2me | Theorems.hex_ea.hex_b2.Thm_GlobalTheory_admissibleConstants_closed_under_sizeBounds
-- name    : GlobalTheory.admissibleConstants_closed_under_sizeBounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:50:00.796681+00:00
-- url     : https://prove2.me/theorems/eab2173d-9c97-5801-9ca4-b68a12c43fc5
-- title:
--   Global Theory: admissible Constants closed under size Bounds
-- statement:
--   The Global Theory construction uses the admissible Constants closed under size Bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleConstantsClosedUnderSizeBounds.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleConstantsClosedUnderSizeBounds.lean#L10-L18

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_37.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleComplementTwoAlongFamilyStatement
import Definitions.hex_50.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleConstantsClosedUnderSizeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory

theorem GlobalTheory.admissibleConstants_closed_under_sizeBounds : ∀ (𝒞 : FamClass), (∀ {eps : ℝ} (Fm : FamP eps), 𝒞 Fm → TuSize Fm ∧ DGamSize Fm) →
    Closed 𝒞 (fun Fm _ => Formalism.MainNotions.WeightDegreeSizes.FamilySecondComplementInputs Fm) := by sorry
