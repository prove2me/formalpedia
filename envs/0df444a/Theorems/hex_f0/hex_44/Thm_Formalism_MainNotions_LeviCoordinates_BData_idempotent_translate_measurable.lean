-- Prove2me | Theorems.hex_f0.hex_44.Thm_Formalism_MainNotions_LeviCoordinates_BData_idempotent_translate_measurable
-- name    : Formalism.MainNotions.LeviCoordinates.BData.idempotent_translate_measurable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:18:38.157455+00:00
-- url     : https://prove2.me/theorems/f0448678-0405-5c19-875d-6f0afafeff8b
-- title:
--   BData: idempotent translate measurable
-- statement:
--   The BData construction uses the idempotent translate measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/IdempotentTranslateMeasurable.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/IdempotentTranslateMeasurable.lean#L72-L75

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}

theorem Formalism.MainNotions.LeviCoordinates.BData.idempotent_translate_measurable (hX : X.Hyp) (g : Mat X.k X.r) : AEStronglyMeasurable (fun y => X.E2 g (Matrix.of y)) X.μG := by sorry
