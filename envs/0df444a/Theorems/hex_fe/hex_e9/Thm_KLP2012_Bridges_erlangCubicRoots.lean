-- Prove2me | Theorems.hex_fe.hex_e9.Thm_KLP2012_Bridges_erlangCubicRoots
-- name    : KLP2012.Bridges.erlangCubicRoots
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:54:24.994262+00:00
-- url     : https://prove2.me/theorems/fee966f1-1208-524a-b909-60d44a465640
-- title:
--   Rational root isolation for the two Erlang-2 scale transforms
-- statement:
--   Use intermediate values and exact rational arithmetic at endpoints of six disjoint intervals for the original and shifted cubic polynomials.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib

noncomputable section
open Set

private def poly (c t : ℝ) : ℝ := (c*t-101/10)*(1+t)^2+10

theorem KLP2012.Bridges.erlangCubicRoots :
    (∃ a ∈ Icc (-149398168/10^8 : ℝ) (-149398166/10^8),
     ∃ b ∈ Icc (-6625987/10^8 : ℝ) (-6625985/10^8),
     ∃ p ∈ Icc (4887239/10^8 : ℝ) (4887241/10^8),
       ((2067/100:ℝ)*a-101/10)*(1+a)^2+10=0 ∧
       ((2067/100:ℝ)*b-101/10)*(1+b)^2+10=0 ∧
       ((2067/100:ℝ)*p-101/10)*(1+p)^2+10=0) ∧
    (∃ a ∈ Icc (-198729704/10^8 : ℝ) (-198729702/10^8),
     ∃ b ∈ Icc (-498245/10^8 : ℝ) (-498243/10^8),
     ∃ p ∈ Icc (12624227946/10^8 : ℝ) (12624227949/10^8),
       ((8/100:ℝ)*a-101/10)*(1+a)^2+10=0 ∧
       ((8/100:ℝ)*b-101/10)*(1+b)^2+10=0 ∧
       ((8/100:ℝ)*p-101/10)*(1+p)^2+10=0)  := by sorry
