-- Prove2me | Theorems.hex_dd.hex_50.Thm_PvsNP_AlternatingFeatureSeparation_card_zero_left_contractions_mul_card_patterns_le
-- name    : PvsNP.AlternatingFeatureSeparation.card_zero_left_contractions_mul_card_patterns_le
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T18:41:00.748682+00:00
-- url     : https://prove2.me/theorems/dd506188-c9c6-402e-9f3b-8d66be8063e5
-- title:
--   Zero contractions occupy a small fraction of directions
-- statement:
--   For a nonzero alternating form of arity k+1 over a finite field, the number of directions that make the left contraction zero is at most the size of the vector space divided by the field size to the power k+1. A nonzero witness tuple is supplied.
-- source:
--   Puncture-rank preservation for efficiently computable low-degree Boolean features.

import Mathlib

theorem PvsNP.AlternatingFeatureSeparation.card_zero_left_contractions_mul_card_patterns_le
    {Scalar Vector : Type*} [Field Scalar] [Fintype Scalar] [Fintype Vector]
    [AddCommGroup Vector] [Module Scalar Vector] {k : ℕ}
    (form : Vector [⋀^Fin (k + 1)]→ₗ[Scalar] Scalar) (witness : Fin (k + 1) → Vector)
    (nonzero : form witness ≠ 0) (vanishing : Finset Vector)
    (vanishes : ∀ v ∈ vanishing, form.curryLeft v = 0) :
    vanishing.card * Fintype.card Scalar ^ (k + 1) ≤ Fintype.card Vector := by sorry
