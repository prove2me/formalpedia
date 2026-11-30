-- Prove2me | Theorems.hex_ef.hex_3c.Thm_GlobalTheory_RamGalDVR_isSeparable_of_isField
-- name    : GlobalTheory.RamGalDVR.isSeparable_of_isField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:02:40.444579+00:00
-- url     : https://prove2.me/theorems/ef3c0e78-5794-4482-a7bd-dfd9f9b42cdc
-- title:
--   Ram Gal DVR: is Separable of is Field
-- statement:
--   The Ram Gal DVR construction uses the is Separable of is Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationIdxDvdOfGaloisDegreeDvdUnitDvr.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationIdxDvdOfGaloisDegreeDvdUnitDvr.lean#L29-L34

import Mathlib
import Definitions.hex_99.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationIdxDvdOfGaloisDegreeDvdUnitDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.RamGalDVR

theorem GlobalTheory.RamGalDVR.isSeparable_of_isField {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    [Module.Finite F E] (hF : IsField F) (hE : IsField E)
    (h : (Module.finrank F E : F) ≠ 0) : Algebra.IsSeparable F E := by sorry
