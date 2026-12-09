-- Prove2me | Theorems.hex_e6.hex_29.Thm_Renaud2019_Parisian_Bridges_compactContinuousDerivativeLipschitz
-- name    : Renaud2019.Parisian.Bridges.compactContinuousDerivativeLipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:56:29.993798+00:00
-- url     : https://prove2.me/theorems/e6292eda-0601-5d2e-b389-ecdab018a236
-- title:
--   Compact continuous derivative lipschitz
-- statement:
--   The compact continuous derivative lipschitz step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue

open Set
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.compactContinuousDerivativeLipschitz (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (hS : HasCompactSupport g) :
    ∃ M : ℝ≥0, LipschitzWith M g := by sorry
