-- Prove2me | Theorems.hex_f5.hex_0c.Thm_GlobalTheory_TwistDatumRight_det_topL_mul_right
-- name    : GlobalTheory.TwistDatumRight.det_topL_mul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:11:19.299654+00:00
-- url     : https://prove2.me/theorems/f50c1edd-2a57-50ee-867b-d5288966c75b
-- title:
--   Twist Datum Right: det top L mul right
-- statement:
--   The Twist Datum Right construction uses the det top L mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowZeroMulRightIff.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowZeroMulRightIff.lean#L31-L33

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowZeroMulRightIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Datum
open scoped Matrix
open GlobalTheory GlobalTheory.TwistDatumRight
variable {κ : Type} [CommRing κ] {b r : ℕ}

theorem GlobalTheory.TwistDatumRight.det_topL_mul_right (y : Matrix (Fin b) (Fin r) κ) (h : GL (Fin r) κ) :
    (topL r (y * h.1)).det = ((Matrix.GeneralLinearGroup.det h : κˣ) : κ) * (topL r y).det := by sorry
