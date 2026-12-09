-- Prove2me | Theorems.hex_ed.hex_fb.Thm_Helfgott_integral_etaSq_book
-- name    : Helfgott.integral_etaSq_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T10:39:21.904804+00:00
-- url     : https://prove2.me/theorems/edfb5840-5e4b-5fec-bddf-87b0bc64ef43
-- title:
--   $L^2$ mass of the Gaussian profile is $3\sqrt\pi/8$
-- statement:
--   With $\eta(v)^2=(v^2e^{-v^2/2})^2$, one has $\int_0^{\infty}\eta(v)^2\,dv=\frac{3\sqrt\pi}{8}\approx0.6647$. This is the constant in the critical-line Plancherel mass $2\pi\cdot0.6647$ of the explicit-formula smoothing.
-- source:
--   TernaryGoldbach.Explicit.MellinPlancherel.integral_etaSq

import Mathlib
import Definitions.hex_61.hex_8b.Def_Helfgott_etaSq
open Real MeasureTheory Set Filter
open scoped Real

namespace Helfgott

theorem integral_etaSq_book : ∫ v in Set.Ioi (0 : ℝ), etaSq v = 3 * √π / 8 := by sorry

end Helfgott
