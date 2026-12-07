-- Prove2me | Theorems.hex_fd.hex_5b.Thm_GlobalTheory_FockInclK_mul_frame_eq_frame_mul_exp_extMat
-- name    : GlobalTheory.FockInclK.mul_frame_eq_frame_mul_exp_extMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:51:40.039392+00:00
-- url     : https://prove2.me/theorems/fd5b4d5d-644f-55ac-891c-5fe7646279f0
-- title:
--   Fock Incl K: mul frame eq frame mul exp ext Mat
-- statement:
--   The Fock Incl K construction uses the mul frame eq frame mul exp ext Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvectorFixedByCompactCommuting.lean#L22-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvectorFixedByCompactCommuting.lean#L22-L89

import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMatTransposeConjTranspose
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorFixedByCompactCommuting
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl GlobalTheory.FockInclK
noncomputable section
open GlobalTheory GlobalTheory.FockInclK

theorem GlobalTheory.FockInclK.mul_frame_eq_frame_mul_exp_extMat (d d₁ R S : ℕ) (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1))
    (K θ : Matrix (Fin d) (Fin d) ℂ)
    (K₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (ιH : Matrix (Fin d) (Fin d₁) ℂ) (Cw : Matrix (Fin d) (Ix (R + 1) (S + 1)) ℂ)
    (C₁w : Matrix (Fin d₁) (Ix R S) ℂ) (Y : Mat R S) (x : Fin d → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hx : ∀ i, x i = c * (Cw i (.inl r₀) + Cw i (.inr s₀))) (hK : K *ᵥ x = x) (hθ : Commute K θ)
    (hJ : θ * Cw = Cw * Jm (R + 1) (S + 1)) (hC : ∀ i a, Cw i (skipIx r₀ s₀ a) = (ιH * C₁w) i a)
    (hι : K * ιH = ιH * K₁) (hY : C₁w * NormedSpace.exp Y = K₁ * C₁w) :
    K * Cw = Cw * NormedSpace.exp (extMat r₀ s₀ Y) := by sorry
