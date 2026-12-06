-- Prove2me | Theorems.hex_f7.hex_d4.Thm_Kyprianou_Ch09_Games_nonconstantOfSublinearLaplaceLossV1
-- name    : Kyprianou.Ch09.Games.nonconstantOfSublinearLaplaceLossV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:18:49.274647+00:00
-- url     : https://prove2.me/theorems/f7d47a4a-cc48-545f-988b-65b62ed09dd1
-- title:
--   Strictly sublinear log-Laplace loss excludes a constant random loss
-- statement:
--   If the log-Laplace loss at twice the argument is strictly smaller than twice the loss at the original argument, the original random loss is not almost surely constant.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Filter
set_option autoImplicit false

/-- Strictly sublinear log-Laplace losses at 1 and 2 exclude an almost
surely constant random jump loss. -/

theorem Kyprianou.Ch09.Games.nonconstantOfSublinearLaplaceLossV1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Ω → ℝ) (J₁ J₂ : ℝ)
    (h₁ : (∫ w, Real.exp (-S w) ∂P) = Real.exp (-J₁))
    (h₂ : (∫ w, Real.exp (-(2:ℝ)*S w) ∂P) = Real.exp (-J₂))
    (hJ : J₂ < 2*J₁) : ∀ c : ℝ, ¬ (S =ᵐ[P] fun _ => c) := by sorry
