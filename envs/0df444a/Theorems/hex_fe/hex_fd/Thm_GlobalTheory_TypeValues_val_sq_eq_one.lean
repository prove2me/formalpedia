-- Prove2me | Theorems.hex_fe.hex_fd.Thm_GlobalTheory_TypeValues_val_sq_eq_one
-- name    : GlobalTheory.TypeValues.val_sq_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:40:23.382142+00:00
-- url     : https://prove2.me/theorems/fefd8a25-dfe9-5cc9-a3ab-3c71f964599f
-- title:
--   Type Values: val sq eq one
-- statement:
--   The Type Values construction uses the val sq eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntValuationEqOfMem.lean#L119-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntValuationEqOfMem.lean#L119-L161

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory GlobalTheory.TypeValues
open Formalism.L2.Col
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem GlobalTheory.TypeValues.val_sq_eq_one (hc : Formalism.BasicNotions.CMData F E) {χ : HChar E} (ht : χ.TrivOn F) {v : HeightOneSpectrum (𝓞 E)}
    (hu : χ.UnrAt v) (hv : conjPrime₂ v = v) : χ.val v ^ 2 = 1 := by sorry
