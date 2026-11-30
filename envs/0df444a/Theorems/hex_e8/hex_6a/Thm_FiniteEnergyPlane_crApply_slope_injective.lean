-- Prove2me | Theorems.hex_e8.hex_6a.Thm_FiniteEnergyPlane_crApply_slope_injective
-- name    : FiniteEnergyPlane.crApply_slope_injective
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-09T22:36:48.90949+00:00
-- url     : https://prove2.me/theorems/e86a17c6-6f19-46c2-9316-3a706727de73
-- title:
--   Injectivity of the slope operator on the cylinder
-- statement:
--   Let $1 < p < \infty$, $a, b \in (0, 2\pi)$, and $\chi : \mathbb{R} \to \mathbb{R}$ smooth with $\chi'(s) = a$ for $s \le -1$ and $\chi'(s) = b$ for $s \ge 1$. Consider on the cylinder $\mathbb{R}\times S^1$ (functions on $\mathbb{R}^2$, $1$-periodic in $t$) the Cauchy-Riemann type operator
--   $$D w = \partial_s w + J_0\,\partial_t w + \chi'(s)\, w, \qquad w : \mathbb{R}\times S^1 \to \mathbb{R}^2,$$
--   i.e. `crApply` with the zero-order term $S(s,t) = \chi'(s)\,\mathbb{1}$, acting on $W^{1,p}$ (`W1p p 1`) with values in $L^p$ (`LpCyl 1 p`).
--
--   Then $D$ is injective: every $w \in W^{1,p}$ with $Dw = 0$ almost everywhere is $0$.
--
--   **Role.** Conjugating by the weight $e^{\chi}$ turns this operator into $\partial_s + J_0\partial_t$ on exponentially weighted spaces whose weights have slopes $a$ and $b$ at the two ends. The statement covers weights that differ at the two ends, so it applies to the tangential part of perturbation problems for holomorphic curves with a removable point at one end and a nondegenerate asymptotic end at the other.
-- source:
--   Setting of C. Wendl, Lectures on Holomorphic Curves in Symplectic and Contact Geometry (arXiv:1011.1690), Ch. 4; used for U. Hryniewicz, Fast finite-energy planes in symplectizations and applications, Trans. AMS 364 (2012), arXiv:0812.4076

import Definitions.hex_e4.hex_1a.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- For slopes `a, b ∈ (0, 2π)` of a smooth weight `χ`, the operator `∂ₛ + J₀ ∂ₜ + χ'(s)` has no
kernel on `W^{1,p}` of the cylinder. -/
theorem crApply_slope_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp' : p ≠ ⊤)
    (a b : ℝ) (ha : a ∈ Ioo 0 (2 * π)) (hb : b ∈ Ioo 0 (2 * π))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχa : ∀ s ≤ -1, deriv χ s = a)
    (hχb : ∀ s ≥ 1, deriv χ s = b) :
    ∀ w ∈ W1p p 1, crApply (fun x => deriv χ x.1 • (1 : Mat 1)) w =ᵐ[cylMeasure] 0 → w = 0 := by
  sorry

end FiniteEnergyPlane
