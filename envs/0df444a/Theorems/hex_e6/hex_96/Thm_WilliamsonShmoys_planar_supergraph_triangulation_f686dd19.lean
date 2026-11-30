-- Prove2me | Theorems.hex_e6.hex_96.Thm_WilliamsonShmoys_planar_supergraph_triangulation_f686dd19
-- name    : WilliamsonShmoys.planar_supergraph_triangulation_f686dd19
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T06:32:05.794461+00:00
-- url     : https://prove2.me/theorems/e696380b-4b6d-4724-976d-9ef4dcaaaead
-- title:
--   Drawable triangulation supergraph on the same vertices
-- statement:
--   Every drawable simple graph on at least three vertices is a subgraph of a drawable graph on the same vertices with exactly three times the number of vertices minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_supergraph_triangulation_f686dd19
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hG : WilliamsonShmoys.HasPlanarDrawingOn G) :
    ∃ K : SimpleGraph V,
      G ≤ K ∧ WilliamsonShmoys.HasPlanarDrawingOn K ∧
        K.edgeSet.ncard + 6 = 3 * Fintype.card V := by
  sorry
