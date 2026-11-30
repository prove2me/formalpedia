-- Prove2me | Theorems.hex_ff.hex_74.Thm_WilliamsonShmoys_planar_graph_has_triangulating_supergraph__p2m_e59a889d_669c_414e_8ddd_df780e6fdba8_a2
-- name    : WilliamsonShmoys.planar_graph_has_triangulating_supergraph__p2m_e59a889d_669c_414e_8ddd_df780e6fdba8_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T05:50:33.651992+00:00
-- url     : https://prove2.me/theorems/ff749fca-dc51-4e6e-b241-1d544557ca96
-- title:
--   Planar graph completion to a triangulation
-- statement:
--   Every drawable simple graph on a finite linearly ordered vertex type with at least three vertices is contained, on the same vertex set, in a drawable graph with exactly 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.planar_graph_has_triangulating_supergraph__p2m_e59a889d_669c_414e_8ddd_df780e6fdba8_a2 {V : Type} [Fintype V] [LinearOrder V] (Y : SimpleGraph V) (hY : WilliamsonShmoys.HasPlanarDrawingOn Y) (hV : 3 ≤ Fintype.card V) : ∃ Z : SimpleGraph V, Y ≤ Z ∧ WilliamsonShmoys.HasPlanarDrawingOn Z ∧ Z.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
