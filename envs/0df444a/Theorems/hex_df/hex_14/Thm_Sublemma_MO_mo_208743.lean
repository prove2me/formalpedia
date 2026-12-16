-- Prove2me | Theorems.hex_df.hex_14.Thm_Sublemma_MO_mo_208743
-- name    : Sublemma.MO.mo_208743
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:34.364539+00:00
-- url     : https://prove2.me/theorems/df14431a-bb59-584c-acd4-478c8ea33f10
-- title:
--   The Gaussian integral on the positive half-line
-- statement:
--   Evaluate the Lebesgue integral
--
--   $$
--   \int_0^\infty e^{-x^2}\,dx=\frac{\sqrt{\pi}}2.
--   $$
-- source:
--   https://mathoverflow.net/questions/208743

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option autoImplicit false
open MeasureTheory Set

namespace Sublemma.MO
theorem mo_208743 : (∫ x in Ioi (0:ℝ), Real.exp (-(x^2))) = Real.sqrt Real.pi / 2 := by sorry
end Sublemma.MO
