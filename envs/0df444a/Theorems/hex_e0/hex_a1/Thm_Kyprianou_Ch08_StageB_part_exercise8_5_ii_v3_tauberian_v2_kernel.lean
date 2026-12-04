-- Prove2me | Theorems.hex_e0.hex_a1.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_kernel
-- name    : Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_kernel
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T15:56:49.174204+00:00
-- url     : https://prove2.me/theorems/e0a189a1-a1c1-5a6b-adcd-f186a9ec03cc
-- title:
--   Kyprianou Chapter 8, Exercise 8.5(ii) v3: Tauberian kernel convergence
-- statement:
--   Kernel convergence for the monotone Tauberian step: under the hypotheses of the finite case, for every polynomial $p$ with $p(0) = 0$, $\beta^2 \int_0^\infty p(e^{-\beta x}) (f(x) - f(0))\,dx \to L \int_0^\infty t\, p(e^{-t})\,dt$ as $\beta \to \infty$ (term-by-term: the $k$-th monomial contributes $\Phi(k\beta)/k^2$ and $\int_0^\infty t e^{-kt} dt = 1/k^2$). Child of part_exercise8_5_ii_v3_tauberian_v2_finite.
-- source:
--   Kyprianou, Fluctuations of Levy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii); Tauberian step (Hardy-Littlewood / Karamata) for scale functions.

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

theorem part_exercise8_5_ii_v3_tauberian_v2_kernel :
    ∀ (f : ℝ → ℝ) (β₀ : ℝ) (G : ℝ → ℝ) (L : ℝ),
  (∀ x : ℝ, 0 ≤ f x) →
  ContinuousOn f (Set.Ici (0 : ℝ)) →
  MonotoneOn f (Set.Ici (0 : ℝ)) →
  (∀ β : ℝ, β₀ < β →
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * f x ∂volume) = G β) →
  Tendsto (fun β : ℝ => β ^ 2 * G β - β * f 0) atTop (𝓝 L) →
  ∀ p : Polynomial ℝ, p.coeff 0 = 0 →
    Tendsto (fun β : ℝ => β ^ 2 * ∫ x in Set.Ioi (0 : ℝ),
        p.eval (Real.exp (-β * x)) * (f x - f 0) ∂volume) atTop
      (𝓝 (L * ∫ t in Set.Ioi (0 : ℝ), t * p.eval (Real.exp (-t)) ∂volume)) := by
  sorry

end Kyprianou.Ch08.StageB
