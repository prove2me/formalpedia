-- Prove2me | Theorems.hex_e3.hex_b7.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence
-- status  : Open
-- author  : @pageman
-- created : 2026-12-04T07:21:17.646349+00:00
-- url     : https://prove2.me/theorems/e3b73af2-b156-5b21-a43f-4c33f36a4b9a
-- title:
--   Result 9.10, ladder repair L1': existence of the ladder exponent with the supremum identity
-- statement:
--   Node L1' of the ladder repair behind Theorem 9.10 of Kyprianou (2006), Chapter 9: existence of the ascending ladder exponent at the fixed horizon rate $q$, in exactly the form the rest of the build consumes. In the full model context there are $a_0 > 0$, $d_0 \ge 0$, a measure $\nu_H$ on $(0,\infty)$ with $\int (1 \wedge x)\,\nu_H(dx) < \infty$, and a function $\kappa : [0,\infty) \to \mathbb{R}$ such that $\kappa$ has the Bernstein (Lévy–Khintchine) representation $$\kappa(\theta) = a_0 + d_0 \theta + \int_{(0,\infty)} (1 - e^{-\theta x})\,\nu_H(dx), \qquad \theta \ge 0,$$ and the ladder form of the Wiener–Hopf supremum identity holds: $$\mathbb{E}\left[e^{-\theta Y}\right] = \frac{a_0}{\kappa(\theta)} = \frac{\kappa(q,0)}{\kappa(q,\theta)}, \qquad \theta \ge 0,$$ for $Y = \bar X_{e_q}$ the supremum at the independent exponential horizon. Here $\kappa(\theta)$ is $\kappa(q,\theta)$, the bivariate ladder exponent of fluctuation theory (Bertoin, Chapter VII; Kyprianou, Theorem 7.11) at the fixed rate $q$, with $a_0 = \kappa(q,0)$ its killing rate. This node repairs the R2 ladder package (nodes L1/L2/L3 of the earlier build): that package carried a height process $H$ and an attainment clause but no clause tying $\kappa(q,\cdot)$ to the law of the supremum, and was satisfiable by the trivial package $H \equiv 0$, $\kappa \equiv 1$ in every model (L1 proved vacuously; L2 disproved by that package against Brownian motion). Here the identity itself is a clause of the package, so the trivial package dies: constant $\kappa$ forces $\mathbb{E}[e^{-\theta Y}] \equiv 1$. No height process, local time, or attainment clause appears — nothing downstream consumes them. The package is satisfiable in the degenerate case of a nonincreasing process ($Y = 0$, $\kappa \equiv a_0$) and in the Poisson case ($\kappa(\theta) = q + (1 - e^{-\theta})$), both checked before publication.
-- source:
--   Kyprianou (2006), Chapter 7 (ladder exponents, Theorem 7.11) and Chapter 9, Theorem 9.10 context; node L1' of the ladder repair in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-04.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_kappaExistence :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (Q : ℕ → Polynomial ℝ)
    (hX : B1.SourceModel P X F)
    (hJump : B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : B1.PositiveJumpMoment jumpMeasure n)
    (hExp : B1.ExponentialHorizon ν q e)
    (hQ : B1.AppellPolynomialFamily (P.prod ν)
      (B1.expMaximum X e) n Q),
    ∃ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ),
      0 < a0 ∧ 0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
      IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
      (∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) ∧
      (∀ θ : ℝ, 0 ≤ θ → (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) = a0 / κ θ) := by
  sorry

end Kyprianou.Ch09
