-- Prove2me | Theorems.hex_fd.hex_e9.Thm_Sublemma_MO_mo_413403
-- name    : Sublemma.MO.mo_413403
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:35.891656+00:00
-- url     : https://prove2.me/theorems/fde9f7f8-3338-5fcc-ab8c-058d618b99da
-- title:
--   One zero forces an exponential convolution to vanish
-- statement:
--   Fix $a\in\mathbb C$, real endpoints $l,h$ and a function $f:\mathbb R\to\mathbb C$. If
--
--   $$
--   F(z)=\int_l^h e^{a(t-z)}f(t)\,dt
--   $$
--
--   vanishes at some complex $z_0$, it vanishes at every complex $z$.
-- source:
--   https://mathoverflow.net/questions/413403

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_413403 : ∀ (a z₀ : ℂ) (lo hi : ℝ) (f : ℝ → ℂ) (_hz : (∫ t in lo..hi, Complex.exp (a * ((t : ℂ) - z₀)) * f t) = 0),
    ∀ z : ℂ, (∫ t in lo..hi, Complex.exp (a * ((t : ℂ) - z)) * f t) = 0 := by sorry
end Sublemma.MO
