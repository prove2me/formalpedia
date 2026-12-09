-- Prove2me | Theorems.hex_fc.hex_37.Thm_Helfgott_integral_norm_sq_flineG_book
-- name    : Helfgott.integral_norm_sq_flineG_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T11:02:01.235668+00:00
-- url     : https://prove2.me/theorems/fc37bd0a-6e16-5e04-9104-f411646d34d3
-- title:
--   Plancherel mass of the critical-line Mellin transform
-- statement:
--   Let $\varphi$ satisfy the Plancherel data $\mathrm{PlancherelData}(\varphi,C,c)$, i.e. $\Phi(u)=e^{-u/2}\varphi(e^{-u})$ is continuous with $|\Phi(u)|\le Ce^{-c|u|}$, $c>0$. Then $\int_{\mathbb R}|F(t)|^2\,dt=2\pi\int_0^{\infty}|\varphi(v)|^2\,dv$, where $F(t)=\mathcal F\Phi(t/2\pi)$ is the Mellin transform of $\varphi$ on $\Re s=1/2$. With $\varphi=\eta$ this gives $2\pi\cdot\frac{3\sqrt\pi}{8}$.
-- source:
--   TernaryGoldbach.Explicit.MellinPlancherelGen.integral_norm_sq_flineG

import Mathlib
import Definitions.hex_79.hex_84.Def_Helfgott_PhiG
import Definitions.hex_94.hex_32.Def_Helfgott_Flines
open Complex MeasureTheory Set Filter FourierTransform
open scoped Real ContDiff SchwartzMap

namespace Helfgott

theorem integral_norm_sq_flineG_book {φ : ℝ → ℂ} {C c : ℝ} (hp : PlancherelData φ C c) :
    ∫ t, ‖flineG φ t‖ ^ 2 = 2 * π * ∫ v in Set.Ioi (0 : ℝ), ‖φ v‖ ^ 2 := by sorry

end Helfgott
