-- Prove2me | Theorems.hex_f0.hex_aa.Thm_CortildKetels2026_rate_vs_sc
-- name    : CortildKetels2026.rate_vs_sc
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:59:08.14319+00:00
-- url     : https://prove2.me/theorems/f0aabd1c-20e0-5fca-8f96-9312a308adf5
-- title:
--   phi(gamma) >= max(1 - gamma mu, gamma L - 1)^2, with equality for gamma L in (0, 1] or [2 - mu/L, 2)
-- statement:
--   For 0 < mu < L and 0 < gamma L < 2, the factor phi(gamma) is at least the exact strongly convex rate max(1 - gamma mu, gamma L - 1)^2, and equals it in the two outer regimes, as stated in the abstract and Figure 1.
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Abstract, Introduction and Figure 1

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem rate_vs_sc (L μ γ : ℝ) (hμ : 0 < μ) (hμL : μ < L) (hγ : 0 < γ) (hγL : γ * L < 2) :
    max (1 - γ * μ) (γ * L - 1) ^ 2 ≤ gdRate L μ γ ∧
    (γ * L ≤ 1 ∨ 2 - μ / L ≤ γ * L → gdRate L μ γ = max (1 - γ * μ) (γ * L - 1) ^ 2) := by
  sorry

end CortildKetels2026
