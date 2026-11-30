-- Prove2me | Theorems.hex_fe.hex_86.Thm_WilliamsonShmoys_has_triangular_map_of_maximal_planar_drawing__p2m_8b018285_4ad7_4c76_beb1_fed47f71a69b_a1
-- name    : WilliamsonShmoys.has_triangular_map_of_maximal_planar_drawing__p2m_8b018285_4ad7_4c76_beb1_fed47f71a69b_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T18:29:36.63777+00:00
-- url     : https://prove2.me/theorems/fe860f1c-6599-42e8-850c-50d6abf755f9
-- title:
--   Extract a triangular map from a maximal planar drawing
-- statement:
--   A connected simple graph with at least three vertices, a crossing-free drawing, and the extremal planar edge count admits a finite oriented triangular map whose darts, corners, coverage, connectivity, and vertex rotations satisfy the existing `TriangularMap` structure. This isolates the topological construction from the later finite reindexing. Its proof route is to extract facial boundary walks from the drawing, use the planar edge bound and equality to show every face is triangular, and verify the map incidence and rotation properties. This is the main remaining mathematical obligation.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_6f.hex_5c.Def_WilliamsonShmoys_TriangularMap
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.has_triangular_map_of_maximal_planar_drawing__p2m_8b018285_4ad7_4c76_beb1_fed47f71a69b_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hV : 3 ≤ Fintype.card V)
    (hconn : H.Connected)
    (hcount : H.edgeSet.ncard + 6 = 3 * Fintype.card V) :
    ∃ (F : Type) (instF : Fintype F),
      Nonempty (@WilliamsonShmoys.TriangularMap V ‹Fintype V› H F instF) := by sorry
