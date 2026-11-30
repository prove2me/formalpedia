-- Prove2me | Theorems.hex_e5.hex_35.Thm_WilliamsonShmoys_planar_edge_count_upper_bound_c61b3391
-- name    : WilliamsonShmoys.planar_edge_count_upper_bound_c61b3391
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T10:01:00.896487+00:00
-- url     : https://prove2.me/theorems/e5353655-6e36-4f8a-9c6f-9dc545c5cbf9
-- title:
--   Euler bound for a finite simple planar graph
-- statement:
--   A finite simple graph with a crossing-free drawing and at least three vertices has at most three times its number of vertices minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_edge_count_upper_bound_c61b3391
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G) :
    G.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by sorry
