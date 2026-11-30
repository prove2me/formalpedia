-- Prove2me | Theorems.hex_e0.hex_96.Thm_JHolomorphic_integral_eq_zero_of_hasDerivAt_off
-- name    : JHolomorphic.integral_eq_zero_of_hasDerivAt_off
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T16:09:40.703612+00:00
-- url     : https://prove2.me/theorems/e0963e14-2609-52eb-946c-80d2fbcdd368
-- title:
--   The integral of the derivative of a compactly supported function vanishes despite one non-differentiable point
-- statement:
--   Let $E$ be a real Banach space, $r_0\in\mathbb R$, and $g,g':\mathbb R\to E$. Suppose $g$ is continuous with compact support, $g$ is differentiable at every $r\ne r_0$ with derivative $g'(r)$, and $g'$ is integrable on $\mathbb R$. Then $\int_{\mathbb R}g'(r)\,dr=0$.
--
--   Role: a version of the fundamental theorem of calculus that tolerates one point where differentiability fails, for use along lines that cross a curve where a function is only continuous.
--
--   **Formalization Note** Differentiability is `HasDerivAt g (g' r) r` for `r ≠ r₀`; nothing is assumed about `g' r₀`. Integrability is `Integrable g'` for Lebesgue measure.
-- source:
--   Standard real analysis (fundamental theorem of calculus)

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.Compact

namespace JHolomorphic

open MeasureTheory Set Filter Topology

/-- Let `g : ℝ → E` be continuous with compact support and differentiable at every point other
than `r₀`, with derivative `g'` there, and suppose `g'` is integrable on `ℝ`. Then `∫ g' = 0`. -/
theorem integral_eq_zero_of_hasDerivAt_off {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' : ℝ → E} (r₀ : ℝ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hd : ∀ r, r ≠ r₀ → HasDerivAt g (g' r) r)
    (hi : Integrable g') : ∫ r, g' r = 0 := by
  sorry

end JHolomorphic
