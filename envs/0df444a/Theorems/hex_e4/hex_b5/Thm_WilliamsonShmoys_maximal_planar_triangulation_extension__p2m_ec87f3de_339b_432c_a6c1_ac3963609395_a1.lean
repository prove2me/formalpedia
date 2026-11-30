-- Prove2me | Theorems.hex_e4.hex_b5.Thm_WilliamsonShmoys_maximal_planar_triangulation_extension__p2m_ec87f3de_339b_432c_a6c1_ac3963609395_a1
-- name    : WilliamsonShmoys.maximal_planar_triangulation_extension__p2m_ec87f3de_339b_432c_a6c1_ac3963609395_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T09:26:36.33559+00:00
-- url     : https://prove2.me/theorems/e4b54fa0-8696-482b-974e-2350a87956d8
-- title:
--   Extend a planar drawing to a triangulated planar graph
-- statement:
--   Every drawable finite simple graph on at least three vertices can be extended, on the same vertices, to a drawable graph with exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_triangulation_extension__p2m_ec87f3de_339b_432c_a6c1_ac3963609395_a1 {V : Type} [Fintype V] [LinearOrder V] (N : SimpleGraph V) (hV : 3 ≤ Fintype.card V) (hDraw : WilliamsonShmoys.HasPlanarDrawingOn N) : ∃ Q : SimpleGraph V, N.edgeSet ⊆ Q.edgeSet ∧ WilliamsonShmoys.HasPlanarDrawingOn Q ∧ Q.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
