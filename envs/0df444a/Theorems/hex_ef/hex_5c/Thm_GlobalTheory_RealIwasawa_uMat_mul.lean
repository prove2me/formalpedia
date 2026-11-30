-- Prove2me | Theorems.hex_ef.hex_5c.Thm_GlobalTheory_RealIwasawa_uMat_mul
-- name    : GlobalTheory.RealIwasawa.uMat_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:08:18.242593+00:00
-- url     : https://prove2.me/theorems/ef5ca103-cba8-4d90-ae61-776e34de3cb8
-- title:
--   Real Iwasawa: u Mat mul
-- statement:
--   The Real Iwasawa construction uses the u Mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionUnitaryIsotropicFlag.lean#L368-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionUnitaryIsotropicFlag.lean#L368-L368

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryCommMulEqOfGram
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
variable {n : ℕ}
variable {ε : Fin n → Bool}

theorem GlobalTheory.RealIwasawa.uMat_mul (g h : Formalism.REAL.UJ ε) : uMat (g * h) = uMat g * uMat h := by sorry
