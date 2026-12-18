-- Prove2me | Theorems.hex_fc.hex_9f.Thm_CortildKetels2026_thm_GD
-- name    : CortildKetels2026.thm_GD
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:14:50.724099+00:00
-- url     : https://prove2.me/theorems/fc9f17e9-138f-59ff-a9b2-fc69aedc49f3
-- title:
--   Theorem 3.1: gradient descent under PL satisfies f(x_K) - inf f <= prod phi(gamma_k) (f(x_0) - inf f)
-- statement:
--   Let f be L-smooth and satisfy PL with 0 < mu < L, and let gamma_k lie in (0, 2/L). Gradient descent satisfies f(x_K) - inf f <= (product over k < K of phi(gamma_k)) (f(x_0) - inf f) for every K.
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Theorem 3.1 (thm:GD)

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem thm_GD {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L μ : ℝ) (hf : LSmooth L f) (hPL : PLIneq μ f)
    (hμ : 0 < μ) (hμL : μ < L) (γ : ℕ → ℝ) (hγ : ∀ k, 0 < γ k ∧ γ k < 2 / L) (x₀ : E) (K : ℕ) :
    f (gdIter f γ x₀ K) - (⨅ y, f y) ≤ (∏ k ∈ Finset.range K, gdRate L μ (γ k)) * (f x₀ - ⨅ y, f y) := by
  sorry

end CortildKetels2026
