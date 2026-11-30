-- Prove2me | Theorems.hex_f9.hex_d0.Thm_GlobalTheory_T_gaussian_polynomial_multiples_dense
-- name    : GlobalTheory.T.gaussian_polynomial_multiples_dense
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:13:57.540898+00:00
-- url     : https://prove2.me/theorems/f9d08422-b2a3-5974-92cb-31ace1588175
-- title:
--   T: gaussian polynomial multiples dense
-- statement:
--   The T construction uses the gaussian polynomial multiples dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianPolynomialMultiplesDenseStatement.lean#L5-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianPolynomialMultiplesDenseStatement.lean#L5-L11

import Mathlib
import Definitions.hex_d2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPolynomialMultiplesDense
import Mathlib
import Definitions.hex_55.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPolynomialMultiplesDenseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gaussian_polynomial_multiples_dense : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℂ), (∀ x, x ≠ 0 → 0 < (Q x x).re) →
    ∀ g : SchwartzMap V ℂ, (∀ x, g x = Complex.exp (-(Q x x))) →
    ∀ N : Submodule ℂ (SchwartzMap V ℂ), g ∈ N →
    (∀ f ∈ N, ∀ ℓ : V →ₗ[ℝ] ℝ, ∃ f₁ ∈ N, ∀ x, f₁ x = (ℓ x : ℂ) * f x) →
    Dense (N : Set (SchwartzMap V ℂ)) := by sorry
