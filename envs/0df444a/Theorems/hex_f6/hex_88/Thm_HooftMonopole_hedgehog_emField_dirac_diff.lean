-- Prove2me | Theorems.hex_f6.hex_88.Thm_HooftMonopole_hedgehog_emField_dirac_diff
-- name    : HooftMonopole.hedgehog_emField_dirac_diff
-- status  : Proved
-- author  : @steinfurt
-- created : 2026-12-11T19:49:01.989677+00:00
-- url     : https://prove2.me/theorems/f688f853-55eb-520e-9076-0b81019e677d
-- title:
--   The hedgehog electromagnetic tensor is the Dirac field (differentiable profiles)
-- statement:
--   Let $e>0$, let $q,w:\mathbb R\to\mathbb R$ be radial profiles that are differentiable at $r=|x|$, let $x\ne0$ with $q(r)>0$, and consider the hedgehog fields
--   $$
--   Q_a(x)=x_a\,q(r),\qquad W^a_{\ i}(x)=\varepsilon_{iab}\,x_b\,w(r),\qquad r=|x|.
--   $$
--   Then the gauge-invariant electromagnetic tensor (2.17) is exactly the Dirac monopole field
--   $$
--   F_{ij}(x)=-\frac{1}{e\,r^3}\sum_a\varepsilon_{ija}\,x_a .
--   $$
--
--   This is the pure algebraic half of the statement that the hedgehog field of a monopole carries the Dirac field: it contains no analysis, only the computation of the Fréchet derivatives of the ansatz, the covariant derivatives, the field strength, and the two contractions with the Higgs isovector. Differentiability of the profiles is exactly the hypothesis under which the computation makes sense; it is supplied for smooth hedgehog fields by `HooftMonopole.profiles_differentiable`.
--
--   The identity is independent of the profiles: every unit-radial hedgehog configuration carries the same gauge-invariant field, which is why the magnetic charge of the ansatz is fixed by the boundary condition rather than by a singularity.
--
--   **Formalization Note** `emField`, `higgsNormSq`, `hedgehogHiggs`, `hedgehogGauge`, `levi` are the definitions of `HooftMonopole_Defs`. The positivity $q(r)>0$ fixes the sign of the normalisation $\sqrt{Q_aQ_a}=q(r)\,r$.
-- source:
--   G. 't Hooft, Magnetic monopoles in unified gauge theories, Nucl. Phys. B79 (1974) 276-284, https://doi.org/10.1016/0550-3213(74)90486-6, Sect. 2 p. 281, eqs. (2.8), (2.17), (2.20)

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial

open MeasureTheory Filter Topology Real

namespace HooftMonopole

theorem hedgehog_emField_dirac_diff (e : ℝ) (he : 0 < e) (q w : ℝ → ℝ) (x : Space) (hx : x ≠ 0)
    (hqd : DifferentiableAt ℝ q ‖x‖) (hwd : DifferentiableAt ℝ w ‖x‖) (hq : 0 < q ‖x‖)
    (i j : Fin 3) :
    emField e (hedgehogHiggs q) (hedgehogGauge w) i j x =
      -(1 / (e * ‖x‖ ^ 3)) * ∑ a, levi i j a * x a := by sorry

end HooftMonopole
