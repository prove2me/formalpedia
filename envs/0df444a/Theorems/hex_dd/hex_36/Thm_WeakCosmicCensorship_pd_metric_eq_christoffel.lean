-- Prove2me | Theorems.hex_dd.hex_36.Thm_WeakCosmicCensorship_pd_metric_eq_christoffel
-- name    : WeakCosmicCensorship.pd_metric_eq_christoffel
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T09:18:50.715348+00:00
-- url     : https://prove2.me/theorems/dd363449-974d-581e-a940-7d6d5f637e56
-- title:
--   Metric compatibility of the four-dimensional chart connection
-- statement:
--   Metric compatibility in components: for a metric that is symmetric as a function of the point and invertible at $x$,
--   $$\partial_a g_{bc} = \sum_e \Gamma^e{}_{ab}\,g_{ec} + \sum_e \Gamma^e{}_{ac}\,g_{be},$$
--   which is $\nabla_a g_{bc} = 0$ for the chart connection. It is the four-dimensional statement whose three-dimensional analogue `pd3_metric_eq_christoffel3` underlies the constraint assembly, and the identity that first-pair antisymmetry of the Riemann tensor is equivalent to.
-- source:
--   R. M. Wald, General Relativity (1984), Appendix B; chart calculus of the development

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- Metric compatibility of the four-dimensional chart connection: the derivative of a component
of `g` is the Christoffel symbol contracted with `g`. -/
theorem pd_metric_eq_christoffel (g : MetricField) (x : Coords) (hdet : IsUnit (g x).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (a b c : Fin 4) :
    pd a (fun z => g z b c) x
      = ∑ e : Fin 4, christoffel g e a b x * g x e c
        + ∑ e : Fin 4, christoffel g e a c x * g x b e := by
  sorry

end WeakCosmicCensorship
