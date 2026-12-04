-- Prove2me | Theorems.hex_ec.hex_00.Thm_GlobalTheory_PsCo_PcdConjLow_conjTranspose_signForm_diag_eq_signed_sum_col
-- name    : GlobalTheory.PsCo.PcdConjLow.conjTranspose_signForm_diag_eq_signed_sum_col
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:40:58.000934+00:00
-- url     : https://prove2.me/theorems/ec0093ac-dc9b-5a69-b9c1-ccba4898d797
-- title:
--   Pcd Conj Low: conj Transpose sign Form diag eq signed sum col
-- statement:
--   The Pcd Conj Low construction uses the conj Transpose sign Form diag eq signed sum col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L289-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L289-L298

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL (UJ KG toM Jm Kset inUJ)
open GlobalTheory.PsCo.Pc1 (rM Mode)
open scoped Matrix
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdConjLow
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.PsCo.PcdConjLow.conjTranspose_signForm_diag_eq_signed_sum_col (N : Matrix (Fin n) (Fin n) ℂ) (c : Fin n) :
    (Nᴴ * Jm ε * N) c c = ((∑ i, (if ε i = true then (1 : ℝ) else -1) * ‖N i c‖ ^ 2 : ℝ) : ℂ) := by sorry
