-- Prove2me | Theorems.hex_fc.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-04T07:42:48.872323+00:00
-- url     : https://prove2.me/theorems/fc205e15-f0e4-5d07-9777-b01b6a828c52
-- title:
--   _rep' child: Bernstein's representation theorem, (0,infty)-smooth form with atom at 0 allowed
-- statement:
--   Bernstein's theorem in the form the _rep' build consumes: if $f$ is completely monotone on $(0,\infty)$ in the corpus's corrected sense (the `_v2` predicate: $C^\infty$ on the open half-line with $(-1)^n f^{(n)}(x) \ge 0$ for $x > 0$), then there is a measure $\sigma$ on $[0,\infty)$ with $f(x) = \int_{[0,\infty)} e^{-xt}\,\sigma(dt)$ for all $x > 0$. Two corrections against the earlier node N2' (bernsteinRepresentation_v2, df7a0326), which is false in substance: (i) the support clause is $\sigma((-\infty, 0)) = 0$, not $\sigma((-\infty, 0]) = 0$ — the atom at $0$ is genuine ($f \equiv 1$ is completely monotone and forces $\sigma = \delta_0$ by Laplace uniqueness, so N2' has no witness for $f \equiv 1$); (ii) the smoothness hypothesis is on $(0,\infty)$ only, since a reciprocal ladder exponent such as $1/(q + 1 - e^{-\theta})$ is singular at $\theta = -\ln(q+1) < 0$ and admits no smooth extension to all of $\mathbb{R}$, so the all-of-$\mathbb{R}$ predicate can never be discharged for the functions this theorem is applied to. Falsify checks: $f \equiv 1 \to \sigma = \delta_0$; $f = e^{-x} \to \sigma = \delta_1$; the step function that killed the unguarded N2 is excluded by smoothness on $(0,\infty)$.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); _rep' repair node in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-04.

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation :
  ∀ f : ℝ → ℝ,
    StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    ∃ σ : Measure ℝ, σ (Set.Iio 0) = 0 ∧
      ∀ x : ℝ, 0 < x → f x = ∫ t in Set.Ici (0 : ℝ), Real.exp (-x * t) ∂σ := by
  sorry

end Kyprianou.Ch09
