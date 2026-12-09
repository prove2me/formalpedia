-- Prove2me | Theorems.hex_ed.hex_20.Thm_Helfgott_norm_le_sobolev_book
-- name    : Helfgott.norm_le_sobolev_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T10:05:37.142644+00:00
-- url     : https://prove2.me/theorems/ed2078d4-8d97-5b1e-8377-35cda05a4798
-- title:
--   Sobolev-type pointwise bound on an interval
-- statement:
--   Let $f:\mathbb R\to\mathbb C$ be everywhere differentiable with derivative $f'$, let $f'$ be continuous, and let $a<b$, $\gamma\in[a,b]$. Then $|f(\gamma)|\le \frac{1}{b-a}\int_a^b|f|+\int_a^b|f'|$.
-- source:
--   TernaryGoldbach.Explicit.LineZeros.norm_le_sobolev

import Mathlib
open Complex MeasureTheory Set Filter
open scoped Real

namespace Helfgott

theorem norm_le_sobolev_book {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    {a b γ : ℝ} (hab : a < b) (hγ : γ ∈ Icc a b) :
    ‖f γ‖ ≤ (1 / (b - a)) * (∫ t in a..b, ‖f t‖) + ∫ t in a..b, ‖f' t‖ := by sorry

end Helfgott
