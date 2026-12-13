-- Prove2me | Theorems.hex_f3.hex_11.Thm_ElliottHalberstam_norm_sum_smooth_le_of_LSeries_bound
-- name    : ElliottHalberstam.norm_sum_smooth_le_of_LSeries_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:01:00.451605+00:00
-- url     : https://prove2.me/theorems/f3111005-507c-5ee8-a4b7-b55555434b14
-- title:
--   A Perron-type bound for smoothed sums
-- statement:
--   Let $b : \mathbb{N} \to \mathbb{C}$, $c \ge 1$, $y > 0$, and suppose $\sum_n |b(n)|\,n^{-c} < \infty$. Let $G$ be integrable with $|D(c + 2\pi i\xi)|\,|K_c(\xi)| \le G(\xi)$ for all $\xi$, where $D(s) = \sum_n b(n)n^{-s}$ and $K_c(\xi) = \dfrac{1}{(c + 2\pi i\xi)(c + 1 + 2\pi i\xi)}$ (`perronKernel`). Then
--   $$\Big|\sum_{1 \le n \le y} b(n)\Big(1 - \frac{n}{y}\Big)\Big| \le y^{c}\int_{\mathbb{R}} G(\xi)\,d\xi.$$
--
--   _Role:_ turns bounds for a Dirichlet series into bounds for smoothed sums of its coefficients.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PerronKernel.lean#L165-L256

import Mathlib
import Definitions.hex_b1.hex_b6.Def_EH_PerronKernel

open MeasureTheory Complex Real Set Filter FourierTransform
open ElliottHalberstam

theorem ElliottHalberstam.norm_sum_smooth_le_of_LSeries_bound {b : ℕ → ℂ} {c y : ℝ} (hc : 1 ≤ c) (hy : 0 < y)
    (hb : LSeriesSummable b c) {G : ℝ → ℝ} (hG : Integrable G)
    (hbound : ∀ ξ : ℝ, ‖LSeries b ((c : ℂ) + 2 * π * ξ * I)‖ * ‖perronKernel c ξ‖ ≤ G ξ) :
    ‖∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, b n * ((1 - n / y : ℝ) : ℂ)‖ ≤ y ^ c * ∫ ξ, G ξ := by sorry
