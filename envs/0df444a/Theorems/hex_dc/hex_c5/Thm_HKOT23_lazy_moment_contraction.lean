-- Prove2me | Theorems.hex_dc.hex_c5.Thm_HKOT23_lazy_moment_contraction
-- name    : HKOT23.lazy_moment_contraction
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-04T17:32:34.361481+00:00
-- url     : https://prove2.me/theorems/dcc5a39e-a25c-5da2-8248-73e32ddf2e0a
-- title:
--   Moment contraction for an exactly binary-seeded lazy random circuit
-- statement:
--   Suppose a moment operator fixes the Haar invariant projection on both sides and has contraction at most one minus the spectral gap on its complement. At each step take that operator with probability a and the identity otherwise. Then after L+1 steps the distance to the Haar projection is at most (1-a γ) raised to L+1. Assigning unused binary seed words to identity enables exact finite sampling without an approximation error or rejection loop.
-- source:
--   Finite-seed implementation of Brandão, Harrow and Horodecki, arXiv:1208.0692v4, Corollary 7; HKOT23 finite circuit tomography.

import Mathlib

set_option autoImplicit false

theorem HKOT23.lazy_moment_contraction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T P : E →L[ℂ] E) (hTP : T * P = P) (hPT : P * T = P)
    (hPP : P * P = P) (hcomp : ‖1 - P‖ ≤ 1)
    (a γ : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hT : ‖T - P‖ ≤ 1 - γ) (L : ℕ) :
    ‖((1-a) • (1 : E →L[ℂ] E) + a • T)^(L+1) - P‖ ≤ (1-a*γ)^(L+1) := by sorry
