-- Prove2me | Theorems.hex_f0.hex_bd.Thm_WilliamsonShmoys_maximal_planar_edge_count_lower_bound_target
-- name    : WilliamsonShmoys.maximal_planar_edge_count_lower_bound_target
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T22:24:46.475508+00:00
-- url     : https://prove2.me/theorems/f0bd4878-746f-4731-843d-27885a71a5a1
-- title:
--   Maximality forces the planar edge count lower bound
-- statement:
--   An inclusion-maximal graph with the given planar drawing and at least three vertices has at least 3|V| − 6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_edge_count_lower_bound_target
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hV : 3 ≤ Fintype.card V)
    (hMax : ∀ K : SimpleGraph V,
      (∀ ⦃u v⦄, H.Adj u v → K.Adj u v) →
      WilliamsonShmoys.HasPlanarDrawingOn K → K = H) :
    3 * Fintype.card V ≤ H.edgeSet.ncard + 6 := by sorry
