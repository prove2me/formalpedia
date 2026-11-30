-- Prove2me | Theorems.hex_f3.hex_4c.Thm_WilliamsonShmoys_maximal_planar_graph_exact_edge_count
-- name    : WilliamsonShmoys.maximal_planar_graph_exact_edge_count
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T10:16:43.175126+00:00
-- url     : https://prove2.me/theorems/f34c64fb-16b8-45c4-bef9-6e5e928ba532
-- title:
--   A maximal drawable graph has the triangulation edge count
-- statement:
--   For at least three vertices, an inclusion-maximal graph admitting the given crossing-free drawing has exactly 3|V|−6 edges. The lower bound on the vertex count is needed for the triangulation formula, including its small cases.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_graph_exact_edge_count
    {V : Type} [Fintype V] [LinearOrder V]
    (J : SimpleGraph V)
    (hV : 3 <= Fintype.card V)
    (hJ : WilliamsonShmoys.HasPlanarDrawingOn J)
    (hmax : ∀ K : SimpleGraph V,
      J ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K = J) :
    J.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
