-- Prove2me | Theorems.hex_f2.hex_94.Thm_PvsNP_GrowingOrModeBarrier_scalar_affine_growing_interval_unique
-- name    : PvsNP.GrowingOrModeBarrier.scalar_affine_growing_interval_unique
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T10:32:30.771066+00:00
-- url     : https://prove2.me/theorems/f294cbbf-25f8-5656-a428-cd9b9bbd918f
-- title:
--   A scalar affine Laurent mode matches at most one translate of a growing interval
-- statement:
--   Over a field, encode an occupied interval of sites zero through t by the polynomial one plus X through X to the t. Assume t is positive. Fix one scalar Laurent multiplier and one forcing polynomial, written after clearing negative exponents by multiplying the equation by a fixed power of X. Apply this same affine update to two nonnegative translates of the interval. If in each case the result is the interval with the same left endpoint and one more occupied site, then the two translations coincide.
-- source:
--   The growing interval of the two-input Boolean OR cellular rule, expressed in the Laurent convolution model.

import Mathlib

set_option autoImplicit false

open Polynomial

theorem PvsNP.GrowingOrModeBarrier.scalar_affine_growing_interval_unique {F : Type} [Field F] (t denominatorShift a b : ℕ)
    (positive : 0 < t) (multiplier forcing : F[X])
    (first : multiplier * (X^a * (∑ i ∈ Finset.range (t+1), X^i)) + forcing =
      X^denominatorShift * (X^a * (∑ i ∈ Finset.range (t+2), X^i)))
    (second : multiplier * (X^b * (∑ i ∈ Finset.range (t+1), X^i)) + forcing =
      X^denominatorShift * (X^b * (∑ i ∈ Finset.range (t+2), X^i))) : a = b := by sorry
