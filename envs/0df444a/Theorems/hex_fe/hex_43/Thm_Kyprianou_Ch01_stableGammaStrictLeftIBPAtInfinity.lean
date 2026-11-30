-- Prove2me | Theorems.hex_fe.hex_43.Thm_Kyprianou_Ch01_stableGammaStrictLeftIBPAtInfinity
-- name    : Kyprianou.Ch01.stableGammaStrictLeftIBPAtInfinity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-19T11:24:22.193054+00:00
-- url     : https://prove2.me/theorems/fe434e63-0e5d-4f41-81c0-8635b187a2e5
-- title:
--   Stable Gamma complex boundary product at infinity
-- statement:
--   Stable Gamma complex boundary product at infinity, retaining the exact primitive (exp(wr)-1)r^(−alpha)/(−alpha), source alpha ∈ (0,1), strict negative real part Re(w)<0. This is an independent half-line integration-by-parts endpoint requirement; near zero the product is O(r^(1-alpha)), and at infinity the negative power tends to zero while exp(wr) decays.
-- source:
--   Kyprianou (2006), Chapter 1, stable complex Gamma deficit integral, integration-by-parts boundary.

import Mathlib
open MeasureTheory Complex Real Set Filter
set_option autoImplicit false

theorem Kyprianou.Ch01.stableGammaStrictLeftIBPAtInfinity
    (alpha : ℝ) (h0 : 0 < alpha) (h1 : alpha < 1)
    (w : ℂ) (hwre : w.re < 0) :
    Tendsto
      (fun r : ℝ => (Complex.exp (w * (r : ℂ)) - 1) *
        (((r ^ (-alpha) / (-alpha) : ℝ)) : ℂ))
      Filter.atTop (nhds (0 : ℂ)) := by sorry
