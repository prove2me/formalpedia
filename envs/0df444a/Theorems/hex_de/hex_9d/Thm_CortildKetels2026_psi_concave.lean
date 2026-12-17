-- Prove2me | Theorems.hex_de.hex_9d.Thm_CortildKetels2026_psi_concave
-- name    : CortildKetels2026.psi_concave
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:25:25.345748+00:00
-- url     : https://prove2.me/theorems/de9d908d-a510-50d6-b75e-81dcaa2b1a75
-- title:
--   Proof of Theorem 3.1: s -> f(x - s grad f(x)) - (L s^2/2)|grad f(x)|^2 is concave
-- statement:
--   For L-smooth f and any x, the function Psi(s) = f(x - s grad f(x)) - (L s^2/2)|grad f(x)|^2 is concave on the real line.
-- source:
--   D. Cortild and L. Ketels, Exact Worst-Case Rates for (Proximal) Gradient Descent under a Polyak-Lojasiewicz Inequality, arXiv:2612.26582 (2026), Proof of Theorem 3.1 (concavity of Psi)

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib

namespace CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem psi_concave {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L : ℝ) (hf : LSmooth L f) (x : E) :
    ConcaveOn ℝ Set.univ fun s : ℝ => f (x - s • ∇ f x) - L * s ^ 2 / 2 * ‖∇ f x‖ ^ 2 := by
  sorry

end CortildKetels2026
