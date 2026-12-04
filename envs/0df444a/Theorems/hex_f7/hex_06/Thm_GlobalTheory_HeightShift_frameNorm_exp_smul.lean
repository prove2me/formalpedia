-- Prove2me | Theorems.hex_f7.hex_06.Thm_GlobalTheory_HeightShift_frameNorm_exp_smul
-- name    : GlobalTheory.HeightShift.frameNorm_exp_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:37:16.358844+00:00
-- url     : https://prove2.me/theorems/f706eae3-d579-5f0e-9c98-2bbc22fb9975
-- title:
--   Height Shift: frame Norm exp smul
-- statement:
--   The Height Shift construction uses the frame Norm exp smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormHeightExpSmul.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormHeightExpSmul.lean#L39-L48

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_c1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormHeightExpSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField Module GlobalTheory.ChowHt GlobalTheory.CompHt MeasureTheory ReciprocityTheory.MultiplicativeHeights
open GlobalTheory GlobalTheory.HeightShift

theorem GlobalTheory.HeightShift.frameNorm_exp_smul {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.det ≠ 0) (t : ℝ) (x : Fin N → ℂ) :
    frameNorm (((Real.exp t : ℝ) : ℂ) • A) x = Real.exp (-t) * frameNorm A x := by sorry
