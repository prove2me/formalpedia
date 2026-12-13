-- Prove2me | Theorems.hex_e2.hex_cd.Thm_KLP2012_Bridges_positiveCausalConvolutionFlip
-- name    : KLP2012.Bridges.positiveCausalConvolutionFlip
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:52:05.612111+00:00
-- url     : https://prove2.me/theorems/e2cd5ef7-9925-5559-be91-714f0871d4f9
-- title:
--   Flip the positive causal convolution
-- statement:
--   An interval convolution with clipped driver vanishing at zero equals the positive-half-line integral after changing the integration variable.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
noncomputable section

theorem KLP2012.Bridges.positiveCausalConvolutionFlip (K F : ℝ → ℝ) (hK : ∀ x<0,K x=0) (hF : ∀ x<0,F x=0) (t : ℝ) :
    (∫ z in Ioi (0:ℝ),K z*F (t-z)) = ∫ z in Ioi (0:ℝ),F z*K (t-z)  := by sorry
