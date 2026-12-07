-- Prove2me | Theorems.hex_f0.hex_76.Thm_WeakCosmicCensorship_riemannLower_antisymm_first_c2
-- name    : WeakCosmicCensorship.riemannLower_antisymm_first_c2
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T09:18:51.612003+00:00
-- url     : https://prove2.me/theorems/f0763e57-7866-5e0a-ad56-b712305925b0
-- title:
--   Antisymmetry of the lowered Riemann tensor in its first pair
-- statement:
--   Let the metric be symmetric as a function of the point, twice continuously differentiable at $x$, with its inverse metric inverting it everywhere, and let the chart Christoffel symbols be differentiable at $x$. Then the fully lowered Riemann tensor is antisymmetric in its first pair,
--   $$R_{abcd} + R_{bacd} = 0.$$
--   The identity is equivalent to metric compatibility of the torsion-free chart connection, and is proved by expanding $\partial\Gamma$ and using that the mixed second derivatives of the metric commute. Symmetry of the metric at the point alone does not suffice: the derivative terms of `riemann` are Fréchet derivatives of the Christoffel symbols, and where those do not exist the junk value zero leaves only the quadratic part, which violates the identity (relative size $2$ on random symmetric data).
-- source:
--   R. M. Wald, General Relativity (1984), Appendix B; chart calculus of the development

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The lowered Riemann tensor is antisymmetric in its first pair, for a metric that is symmetric
as a function of the point, twice differentiable there, with the inverse metric inverting it
everywhere and Christoffel symbols differentiable at the point. -/
theorem riemannLower_antisymm_first_c2 (g : MetricField) (x : Coords)
    (hsym : ∀ y : Coords, ∀ a b : Fin 4, g y a b = g y b a)
    (hinv : ∀ y : Coords, ∀ m j : Fin 4,
      ∑ a : Fin 4, ginv g y a m * g y a j = if m = j then 1 else 0)
    (hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hGamD : ∀ k i j : Fin 4, DifferentiableAt ℝ (christoffel g k i j) x)
    (a b c d : Fin 4) :
    riemannLower g a b c d x + riemannLower g b a c d x = 0 := by
  sorry

end WeakCosmicCensorship
