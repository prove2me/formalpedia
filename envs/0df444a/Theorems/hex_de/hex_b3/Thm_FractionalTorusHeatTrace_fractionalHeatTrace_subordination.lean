-- Prove2me | Theorems.hex_de.hex_b3.Thm_FractionalTorusHeatTrace_fractionalHeatTrace_subordination
-- name    : FractionalTorusHeatTrace.fractionalHeatTrace_subordination
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-01T08:15:55.580154+00:00
-- url     : https://prove2.me/theorems/deb37cc6-bf34-5de4-b0ea-cd4ec783a689
-- title:
--   Bochner subordination representation of the fractional heat trace $\mathcal{Z}_{\Lambda,\alpha}(t)$
-- statement:
--   Let $d \ge 1$, let $\Lambda \subset \mathbb{R}^d$ be a discrete full-rank $\mathbb{Z}$-lattice, let $\alpha \in (0, 2)$, let $\mu_{\alpha/2}$ be a one-sided $(\alpha/2)$-stable subordinator measure, and let $t > 0$. Then the fractional heat trace series $\mathcal{Z}_{\Lambda,\alpha}(t) = \sum_{k \in \Lambda^*} e^{-t(2\pi\|k\|)^\alpha}$ converges unconditionally, the map $u \mapsto \Theta_{\Lambda^*}(t^{2/\alpha} u)$ is $\mu_{\alpha/2}$-integrable on $(0, \infty)$, and
--
--   $$\mathcal{Z}_{\Lambda,\alpha}(t) = \int_{(0,\infty)} \Theta_{\Lambda^*}(t^{2/\alpha} u)\,d\mu_{\alpha/2}(u).$$
--
--   This bridges the nonlocal fractional Laplacian semigroup to the classical Gaussian lattice theta trace.
--
--   **Formalization Note** Integrates over `Set.Ioi 0` with respect to `μ : Measure ℝ` satisfying `IsStableSubordinatorMeasure α μ`.
-- source:
--   Bochner 1949 (doi:10.1073/pnas.35.7.368); Roncal-Stinga 2016 (arXiv:1209.6104)

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice

set_option autoImplicit false

open MeasureTheory

namespace FractionalTorusHeatTrace

theorem fractionalHeatTrace_subordination
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : IsStableSubordinatorMeasure α μ)
    (t : ℝ) (ht : 0 < t) :
    Summable (fun k : dualLattice Λ =>
      Real.exp (-t * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α)) ∧
    IntegrableOn (fun u : ℝ => classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u))
      (Set.Ioi 0) μ ∧
    fractionalHeatTrace Λ α t =
      ∫ u in Set.Ioi 0, classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) ∂μ := by sorry

end FractionalTorusHeatTrace
