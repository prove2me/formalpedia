-- Prove2me | Theorems.hex_fe.hex_ef.Thm_RGGThreshold_rbc_sph_moments
-- name    : RGGThreshold.rbc_sph_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:27:21.907153+00:00
-- url     : https://prove2.me/theorems/feef4f78-a31a-5e7e-b864-1f7287a17f47
-- title:
--   Moments of the first coordinate of a uniform point of $S^{m-1}$
-- statement:
--   Let $m\ge1$ and let $\sigma_m$ be the law of the first coordinate $y_1$ of a uniform point $y$ of the unit sphere $S^{m-1}\subset\mathbb R^m$. Then $\sigma_m$ is a probability measure, it is symmetric ($y_1$ and $-y_1$ have the same law), it is supported in $[-1,1]$, every continuous function is $\sigma_m$-integrable, and
--
--   $$\mathbb E\,y_1^2=\frac1m,\qquad \mathbb E\,y_1^4\le\frac{3}{m^2}.$$
--
--   (In fact $\mathbb E y_1^4=\frac{3}{m(m+2)}$.) These are the second and fourth moments used for the concentration of the projection event $\Pi_s$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480, §4.2 and proof of Lemma 2.5 (§A.2)

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB

open MeasureTheory

namespace RGGThreshold

theorem rbc_sph_moments (m : ℕ) (hm : 1 ≤ m) :
    IsProbabilityMeasure (sphMarg m) ∧
    (sphMarg m).map (fun t : ℝ => -t) = sphMarg m ∧
    (∀ᵐ t ∂(sphMarg m), |t| ≤ 1) ∧
    (∀ f : ℝ → ℝ, Continuous f → Integrable f (sphMarg m)) ∧
    ∫ t, t ^ 2 ∂(sphMarg m) = 1 / (m : ℝ) ∧
    ∫ t, t ^ 4 ∂(sphMarg m) ≤ 3 / (m : ℝ) ^ 2 := by sorry

end RGGThreshold
