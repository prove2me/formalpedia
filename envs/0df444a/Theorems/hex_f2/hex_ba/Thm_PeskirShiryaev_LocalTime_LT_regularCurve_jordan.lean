-- Prove2me | Theorems.hex_f2.hex_ba.Thm_PeskirShiryaev_LocalTime_LT_regularCurve_jordan
-- name    : PeskirShiryaev.LocalTime.LT.regularCurve_jordan
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:02.460254+00:00
-- url     : https://prove2.me/theorems/f2ba1a82-be25-5f91-b8f9-bf5903b2d070
-- title:
--   Jordan decomposition of a regular curve
-- statement:
--   Let $c:\mathbb R_{\ge0}\to\mathbb R$ be continuous and of bounded variation on every $[0,T]$. Then there are continuous nondecreasing functions $p,q$ with $p(0)=q(0)=0$ such that
--
--   $$
--   c(t)=c(0)+p(t)-q(t)\qquad(t\ge0).
--   $$
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.regularCurve_jordan 
    {c : ℝ≥0 → ℝ} (hc : RegularCurve c) :
    ∃ p q : ℝ≥0 → ℝ, Continuous p ∧ Continuous q ∧ Monotone p ∧ Monotone q ∧ p 0 = 0 ∧
      q 0 = 0 ∧ ∀ t, c t = c 0 + p t - q t := by sorry
