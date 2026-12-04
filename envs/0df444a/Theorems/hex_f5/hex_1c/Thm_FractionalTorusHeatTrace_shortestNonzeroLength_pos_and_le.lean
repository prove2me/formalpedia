-- Prove2me | Theorems.hex_f5.hex_1c.Thm_FractionalTorusHeatTrace_shortestNonzeroLength_pos_and_le
-- name    : FractionalTorusHeatTrace.shortestNonzeroLength_pos_and_le
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-01T09:32:38.316152+00:00
-- url     : https://prove2.me/theorems/f51c6b41-4567-5454-a039-89f71e554a69
-- title:
--   Positivity and lower-bound property of shortest nonzero vector length $\ell_{\min}(L)$
-- statement:
--   Let $d \ge 1$ and let $L \subset \mathbb{R}^d$ be any discrete full-rank $\mathbb{Z}$-lattice. Define its shortest nonzero vector length by $\ell_{\min}(L) = \inf \{ \|v\| : v \in L,\ v \neq 0 \}$. Then
--
--   $$\ell_{\min}(L) > 0 \qquad \text{and} \qquad \forall v \in L \setminus \{0\},\quad \ell_{\min}(L) \le \|v\|.$$
--
--   Separating this metric-topological lemma for an arbitrary lattice $L$ allows immediate application to both $\Lambda$ and $\Lambda^*$ without duplicating work.
--
--   **Formalization Note** Formalized via `sInf` on `ℝ` using `DiscreteTopology L` and `IsZLattice ℝ L` in `EuclideanSpace ℝ (Fin d)`.
-- source:
--   Cassels, An Introduction to the Geometry of Numbers (discrete lattice minimum)

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice

set_option autoImplicit false

namespace FractionalTorusHeatTrace

theorem shortestNonzeroLength_pos_and_le
    (d : ℕ) (hd : 1 ≤ d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    0 < shortestNonzeroLength L ∧
    (∀ v ∈ L, v ≠ 0 → shortestNonzeroLength L ≤ ‖v‖) := by sorry

end FractionalTorusHeatTrace
