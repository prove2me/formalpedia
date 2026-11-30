-- Prove2me | Theorems.hex_f5.hex_9b.Thm_WilliamsonShmoys_connected_planar_edge_count_bound__p2m_d40c3a6b_3de6_46aa_9fd1_14fe5823e11e_a1
-- name    : WilliamsonShmoys.connected_planar_edge_count_bound__p2m_d40c3a6b_3de6_46aa_9fd1_14fe5823e11e_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T00:49:44.860865+00:00
-- url     : https://prove2.me/theorems/f59b472f-9ebf-44bd-9cfd-4a86892f90a2
-- title:
--   Connected planar edge bound
-- statement:
--   A connected finite simple graph with at least three vertices and a crossing-free drawing has at most three times its vertex count minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false
open WilliamsonShmoys

theorem WilliamsonShmoys.connected_planar_edge_count_bound__p2m_d40c3a6b_3de6_46aa_9fd1_14fe5823e11e_a1 {V : Type} [Fintype V] [LinearOrder V] (H : SimpleGraph V) (hV : 3 ≤ Fintype.card V) (hHconn : H.Connected) (hHplanar : WilliamsonShmoys.HasPlanarDrawingOn H) : H.edgeSet.ncard ≤ 3 * Fintype.card V - 6 := by sorry
