-- Prove2me | Theorems.hex_ff.hex_59.Thm_CarbonPricingTraffic_section_1_1_piecewise_affine_approximation
-- name    : CarbonPricingTraffic.section_1_1_piecewise_affine_approximation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:41:45.933436+00:00
-- url     : https://prove2.me/theorems/ff59a1c4-b1ce-5875-bdc8-885ed2e075a5
-- title:
--   Strictly increasing piecewise affine functions approximate nondecreasing continuous functions
-- statement:
--   Let $M>0$ and let $f:[0,M]\to\mathbb R$ be continuous and nondecreasing. For every $\varepsilon>0$ there are $n\ge1$, breakpoints
--   $$
--   0=s_0<s_1<\dots<s_n=M,
--   $$
--   and a function $g:\mathbb R\to\mathbb R$ such that:
--
--   1. $g$ is continuous and strictly increasing;
--   2. on every piece $[s_j,s_{j+1}]$, $j<n$, $g$ is affine with positive slope, $g(x)=a_jx+b_j$ with $a_j>0$;
--   3. on the last piece $[M,\infty)$, $g$ is affine with positive slope;
--   4. $|f(x)-g(x)|\le\varepsilon$ for all $x\in[0,M]$.
--
--   The functions $g$ are exactly of the form assumed for the edge travel times in Section 5: continuous, strictly increasing, piecewise affine with finitely many breakpoints and an unbounded last piece. The statement justifies the remark in the overview of contributions that this class approximates any nondecreasing continuous separable travel time function on a compact interval to arbitrary precision.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.1, p. 7 (paragraph 'Piecewise affine travel time functions'); model of Section 5, eq. (10), p. 26

import Mathlib

namespace CarbonPricingTraffic

/-- **Piecewise affine approximation** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Section 1.1, p. 7: "This class of travel-time functions allows
approximating any nondecreasing continuous separable travel time function defined on a compact
interval to arbitrary precision"). For every continuous nondecreasing `f` on `[0, M]` (`M > 0`) and
every `ε > 0` there are breakpoints `0 = s₀ < s₁ < ⋯ < s_n = M` and a continuous, strictly increasing
function `g : ℝ → ℝ` that is affine with positive slope on every piece `[s_j, s_{j+1}]` and on the
last piece `[M, ∞)`, with `|f(x) - g(x)| ≤ ε` for all `x ∈ [0, M]`. -/
theorem section_1_1_piecewise_affine_approximation (M : ℝ) (hM : 0 < M) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 M)) (hmono : MonotoneOn f (Set.Icc 0 M)) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ (n : ℕ) (s : ℕ → ℝ) (g : ℝ → ℝ), 0 < n ∧ s 0 = 0 ∧ s n = M ∧ StrictMono s ∧
      Continuous g ∧ StrictMono g ∧
      (∀ j < n, ∃ a b : ℝ, 0 < a ∧ ∀ x ∈ Set.Icc (s j) (s (j + 1)), g x = a * x + b) ∧
      (∃ a : ℝ, 0 < a ∧ ∀ x, M ≤ x → g x = g M + a * (x - M)) ∧
      ∀ x ∈ Set.Icc 0 M, |f x - g x| ≤ ε := by sorry

end CarbonPricingTraffic
