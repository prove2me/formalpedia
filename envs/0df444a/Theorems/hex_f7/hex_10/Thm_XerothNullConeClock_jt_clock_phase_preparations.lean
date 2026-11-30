-- Prove2me | Theorems.hex_f7.hex_10.Thm_XerothNullConeClock_jt_clock_phase_preparations
-- name    : XerothNullConeClock.jt_clock_phase_preparations
-- status  : Proved
-- author  : @Xeroth
-- created : 2026-11-28T23:42:39.278459+00:00
-- url     : https://prove2.me/theorems/f71073a4-84eb-5482-b46b-1d307da6ca2c
-- title:
--   Identical clock densities and orthogonal phase preparations in capped JT gravity
-- statement:
--   Let $h$ be a continuous complex clock amplitude on a bounded interval and let $F$ be a differentiable cumulative coordinate with derivative $|h|^2$ and endpoints 0 and 1. Each integer phase twist $h(x)\exp(2\pi i n F(x))$ has the same modulus as $h$, while the complex overlap integral of the preparations with indices $m,n$ equals $\delta_{mn}$. The fixed normalized spectator matter state factors out of the overlaps. The result concerns the two-dimensional JT example.
-- source:
--   V. Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Sec. 2, Eqs. (2.14a-c), see https://arxiv.org/html/2611.34924v1#S2.E14

import Mathlib

open MeasureTheory Set Complex AddCircle
open scoped Interval ComplexConjugate

theorem XerothNullConeClock.jt_clock_phase_preparations
    (a b : ℝ) (h : ℝ → ℂ) (F : ℝ → ℝ)
    (hh : Continuous h) (ha : F a = 0) (hb : F b = 1)
    (hF : ∀ x ∈ uIcc a b, HasDerivAt F (‖h x‖ ^ 2) x) :
    (∀ n : ℤ, ∀ x : ℝ, ‖h x * fourier n (F x : AddCircle (1 : ℝ))‖ = ‖h x‖) ∧
    (∀ m n : ℤ, (∫ x in a..b, conj (h x * fourier m (F x : AddCircle (1 : ℝ))) *
      (h x * fourier n (F x : AddCircle (1 : ℝ)))) = (if m = n then (1 : ℂ) else 0)) := by sorry
