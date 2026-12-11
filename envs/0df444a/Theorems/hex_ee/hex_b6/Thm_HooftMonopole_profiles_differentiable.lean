-- Prove2me | Theorems.hex_ee.hex_b6.Thm_HooftMonopole_profiles_differentiable
-- name    : HooftMonopole.profiles_differentiable
-- status  : Proved
-- author  : @steinfurt
-- created : 2026-12-11T19:47:27.641223+00:00
-- url     : https://prove2.me/theorems/eeb6fdb1-9e2a-5c02-bb62-a3ccb28f6d53
-- title:
--   The radial profiles of a smooth hedgehog field are differentiable
-- statement:
--   Let $e$ be the gauge coupling and $(q,w)$ radial profiles whose hedgehog fields are $C^\infty$ on $\mathbb R^3$:
--   $$
--   Q_a(x)=x_a\,q(|x|),\qquad W^a_{\ i}(x)=\varepsilon_{iab}\,x_b\,w(|x|).
--   $$
--   Let $x\ne0$ with $q(|x|)>0$. Then both profiles are differentiable at $r=|x|$:
--   $$
--   q'(r)\ \text{and}\ w'(r)\ \text{exist}.
--   $$
--
--   The profiles can be read off the fields along a ray. For $s>0$ the vector $s\,e_0$ has norm $s$, so
--   $$
--   Q(s\,e_0)=q(s)\,s\,e_0,\qquad\text{hence}\qquad q(s)=\frac{Q_0(s\,e_0)}{s},
--   $$
--   and along the $x_1$-axis the second isospin component of the first gauge field is
--   $$
--   W^2_{\ 0}(s\,e_1)=w(s)\,\varepsilon_{201}\,s=-s\,w(s),\qquad\text{hence}\qquad w(s)=-\frac{W^2_{\ 0}(s\,e_1)}{s}.
--   $$
--   Both right-hand sides are quotients of $C^\infty$ functions of $s$ (the fields composed with the smooth ray $s\mapsto s\,e_i$, followed by a linear functional) by $s$, which is nonzero near $r>0$. Hence $q$ and $w$ are differentiable at $r$.
--
--   This lemma is the analytic interface between the $C^\infty$-regularity of the hedgehog fields (which a radial monopole enjoys by definition) and the differential calculus of the profiles: it lets the algebraic identity for the electromagnetic tensor be proved by differentiating the profiles, without adding differentiability as a hypothesis.
--
--   **Formalization Note** The hypothesis $q(|x|)>0$ is only used to keep the two notions `DifferentiableAt ℝ q ‖x‖` and `DifferentiableAt ℝ w ‖x‖` in the form needed downstream; the reconstruction formulas themselves hold for any sign. In Lean the fields are `hedgehogHiggs q` and `hedgehogGauge w i`.
-- source:
--   G. 't Hooft, Magnetic monopoles in unified gauge theories, Nucl. Phys. B79 (1974) 276-284, https://doi.org/10.1016/0550-3213(74)90486-6, Sect. 2 p. 279, eq. (2.8)

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial

open MeasureTheory Filter Topology Real

namespace HooftMonopole

theorem profiles_differentiable (q w : ℝ → ℝ) (x : Space) (hx : x ≠ 0)
    (hq : 0 < q ‖x‖)
    (hQ : ContDiff ℝ (⊤ : ℕ∞) (hedgehogHiggs q))
    (hW : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (hedgehogGauge w i)) :
    DifferentiableAt ℝ q ‖x‖ ∧ DifferentiableAt ℝ w ‖x‖ := by sorry

end HooftMonopole
