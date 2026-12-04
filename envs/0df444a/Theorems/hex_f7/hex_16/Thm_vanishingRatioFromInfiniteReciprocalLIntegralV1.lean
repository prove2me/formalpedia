-- Prove2me | Theorems.hex_f7.hex_16.Thm_vanishingRatioFromInfiniteReciprocalLIntegralV1
-- name    : vanishingRatioFromInfiniteReciprocalLIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:06:05.906127+00:00
-- url     : https://prove2.me/theorems/f7163745-0e81-5b78-8f0e-f222c1864262
-- title:
--   Reciprocal divergence forces arbitrarily small products
-- statement:
--   Let F and G be nonnegative extended-valued functions. Suppose that F has a finite integral on (0,b], and that 1/G has infinite integral in every right neighborhood (0,r] of zero, with respect to the same measure. Then F(t)G(t) is below every positive threshold at some positive t arbitrarily close to zero within (0,b].
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.11; deterministic support for finite-jump compression

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false

theorem vanishingRatioFromInfiniteReciprocalLIntegralV1
    (rho : Measure ℝ) (F G : ℝ → ℝ≥0∞) (b : ℝ) (hb : 0 < b)
    (hFinite : (∫⁻ t in Ioc 0 b, F t ∂rho) ≠ ⊤)
    (hDivergence : ∀ r : ℝ, 0 < r → (∫⁻ t in Ioc 0 r, (G t)⁻¹ ∂rho) = ⊤)
    (a : ℝ) (ha : 0 < a) (eps : ℝ≥0∞) (heps : eps ≠ 0) :
    ∃ t ∈ Ioc 0 b, t < a ∧ F t * G t < eps := by sorry
