-- Prove2me | Theorems.hex_dc.hex_07.Thm_WeakCosmicCensorship_gauss_curvature_lowered_c3
-- name    : WeakCosmicCensorship.gauss_curvature_lowered_c3
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T22:44:48.71471+00:00
-- url     : https://prove2.me/theorems/dc075b66-baf0-5aab-9fbd-ca0558a5d092
-- title:
--   The Gauss equation for a hypersurface, both sides lowered, at C³
-- statement:
--   Let $g$ be a Lorentzian metric on $U$, $\iota:\mathbb{R}^3\to U$ a $C^3$ immersion of a hypersurface with unit timelike normal $n$ orthogonal to the slice, and let $h_{ab}=g_{AB}\partial_a\iota^A\partial_b\iota^B$, $k_{ab}=-g_{AB}(\partial_a\partial_b\iota^A+\Gamma^A{}_{CD}\partial_a\iota^C\partial_b\iota^D)n^B$.
--
--   **Conclusion:** for all $a,b,c,d$,
--   $$\sum_{ABCD} R_{ABCD}\,\partial_a\iota^A\partial_b\iota^B\partial_c\iota^C\partial_d\iota^D
--    = h_{ae}\,{}^3R^e{}_{bcd} + k_{ac}k_{bd} - k_{ad}k_{bc},$$
--   where $R_{ABCD}$ is the ambient Riemann tensor **lowered** with $g$, and ${}^3R^e{}_{bcd}$ is the Riemann tensor of $h$ contracted with $h_{ae}$.
--
--   **Why $C^3$ and not $C^2$.** The intrinsic term is built from the chart Christoffel symbols of $h$, and ${}^3R$ differentiates them.  Those symbols are differentiable at the point only when the second derivatives of $\iota$ are there, which $C^2$ does not supply: $h=J^{\mathsf T}gJ$ is then $C^1$, so $\partial h$ can have a kink.  In Lean `pd3` is `fderiv`, whose value where the function is not differentiable is the junk value $0$, and the derivative it drops is not zero.  The earlier statement of this identity at $C^2$ is therefore not provable from its hypotheses and is deprecated.
--
--   **Checks.** `scripts/checks/check_gauss_lowered_c3.py` exhibits the failure at $C^2$ on the flat metric: the ambient side and the true right-hand side are both $0$, the published one is $5/3$.  `scripts/checks/check_gauss_identity_schwarzschild.py` checks the identity itself in exact arithmetic on the tilted slice $t=\tau$, $r=3M+\beta\tau$ of Schwarzschild ($\beta=1/2$ and $1$): the residual is $0$ for all $81$ index combinations, the form with $k_{ac}k_{bd}$ and $k_{ad}k_{bc}$ exchanged fails by $4.8$ and $0.75$, the ambient Ricci tensor vanishes and its Kretschmann scalar is $48M^2/r^6$.
-- source:
--   Wald, General Relativity (1984), ch. 10; Poisson, A Relativist's Toolkit, ch. 3

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

theorem gauss_curvature_lowered_c3 (U : Set Coords) (g : MetricField) (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = (∑ e : Fin 3, inducedMetric g ι x a e * riemann3 (inducedMetric g ι) e b c d x)
        + secondFundForm g ι n x a c * secondFundForm g ι n x b d
        - secondFundForm g ι n x a d * secondFundForm g ι n x b c := by sorry

end WeakCosmicCensorship
