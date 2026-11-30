-- Prove2me | Theorems.hex_f6.hex_57.Thm_GlobalTheory_EigenvalueNormSignature_det_ne_zero_of_sig
-- name    : GlobalTheory.EigenvalueNormSignature.det_ne_zero_of_sig
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:09:18.653147+00:00
-- url     : https://prove2.me/theorems/f6578669-c16d-5fc8-860f-f20bc22f0e2b
-- title:
--   Eigenvalue Norm Signature: det ne zero of sig
-- statement:
--   The Eigenvalue Norm Signature construction uses the det ne zero of sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvalueNormSqOfSimilitudeHermitianSignature.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvalueNormSqOfSimilitudeHermitianSignature.lean#L14-L30

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_c1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormNegOnOrthogonalOfPositiveIndexOne
import Definitions.hex_e7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefOfHermitianMatrixPositiveIndexEqZero
import Definitions.hex_87.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueNormSqOfSimilitudeHermitianSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.EigenvalueNormSignature

theorem GlobalTheory.EigenvalueNormSignature.det_ne_zero_of_sig {n : ℕ} {h : Matrix (Fin n) (Fin n) ℂ} (hh : h.IsHermitian)
    (hs : sigPosH hh + sigNegH hh = n) : h.det ≠ 0 := by sorry
