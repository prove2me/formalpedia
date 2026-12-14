-- Prove2me | Theorems.hex_e9.hex_fc.Thm_PoincareFormalization_isZero_top_homology_of_noncompact_manifold
-- name    : PoincareFormalization.isZero_top_homology_of_noncompact_manifold
-- status  : Open
-- author  : @ichxorya
-- created : 2026-12-14T03:51:02.204973+00:00
-- url     : https://prove2.me/theorems/e9fc70a3-5b43-571c-9fc2-801fe1ca73a4
-- title:
--   Top singular homology vanishes on connected noncompact $n$-manifolds
-- statement:
--   Let $n \ge 1$ be a positive integer, let $R$ be any ring, and let $M$ be a connected, noncompact, Hausdorff topological $n$-manifold without boundary (locally homeomorphic to $\mathbb{R}^n$). Then the $n$-th singular homology group of $M$ with coefficients in $R$ vanishes:
--
--   $$H_n(M; R) = 0.$$
--
--   This is the degree-$n$ statement of Hatcher's Proposition 3.29, holding for arbitrary coefficient rings $R$ without any orientability hypothesis on $M$ (taking $R = \mathbb{Z}/2\mathbb{Z}$ in particular distinguishes closed manifolds from noncompact manifolds up to homotopy equivalence).
--
--   **Formalization Note** Both $M$ and $R$ are formulated universe-polymorphically in `Type u` so the theorem applies directly to manifolds `M : Type*` without an auxiliary `Small.{0}` assumption.
-- source:
--   A. Hatcher, Algebraic Topology, Cambridge University Press, 2002 (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 3.3, Proposition 3.29, p. 236 (if M is a connected noncompact n-manifold, then H_i(M; R) = 0 for i >= n and any coefficient group R).

import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits

set_option autoImplicit false

open CategoryTheory Limits AlgebraicTopology

namespace PoincareFormalization

theorem isZero_top_homology_of_noncompact_manifold.{u}
    (R : Type u) [Ring R] (n : ℕ) (hn : 1 ≤ n)
    (M : Type u) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ConnectedSpace M] (hnc : ¬ CompactSpace M) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).obj (TopCat.of M)) := by
  sorry

end PoincareFormalization
