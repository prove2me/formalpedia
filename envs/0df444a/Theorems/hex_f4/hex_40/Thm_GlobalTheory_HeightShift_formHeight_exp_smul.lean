-- Prove2me | Theorems.hex_f4.hex_40.Thm_GlobalTheory_HeightShift_formHeight_exp_smul
-- name    : GlobalTheory.HeightShift.formHeight_exp_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:37:20.207171+00:00
-- url     : https://prove2.me/theorems/f4405a1e-4cb9-5a09-b39e-a402f8ed3ece
-- title:
--   Height Shift: form Height exp smul
-- statement:
--   The Height Shift construction uses the form Height exp smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormHeightExpSmul.lean#L50-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormHeightExpSmul.lean#L50-L74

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

theorem GlobalTheory.HeightShift.formHeight_exp_smul {F : Type} [Field F] [NumberField F] {B N n : ℕ} (hN : 0 < N) (δ : ℕ)
    (w : Matrix (Fin N) (Fin n) F) {A : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ σ, (A σ).det ≠ 0)
    {f : MvPolynomial (Fin B × Fin N) F} (hf : f ≠ 0) (ha : IsMultiHomogeneous (fun _ => δ) f)
    (t : (F →+* ℂ) → ℝ) :
    formHeight δ w (fun σ => ((Real.exp (t σ) : ℝ) : ℂ) • A σ) f =
      formHeight δ w A f + (B : ℝ) * δ * ((∑ σ, t σ) / (finrank ℚ F : ℝ)) := by sorry
