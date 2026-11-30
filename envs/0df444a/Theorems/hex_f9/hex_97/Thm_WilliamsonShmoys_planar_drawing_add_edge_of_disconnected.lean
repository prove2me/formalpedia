-- Prove2me | Theorems.hex_f9.hex_97.Thm_WilliamsonShmoys_planar_drawing_add_edge_of_disconnected
-- name    : WilliamsonShmoys.planar_drawing_add_edge_of_disconnected
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T04:14:08.906918+00:00
-- url     : https://prove2.me/theorems/f997d51c-2d07-4a75-a4a5-942af2dedcef
-- title:
--   Strict planar supergraph extension for a disconnected drawing
-- statement:
--   If a graph on at least three vertices has a crossing-free drawing and is disconnected, it has a strictly larger planar supergraph on the same vertices.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_add_edge_of_disconnected
    {V : Type} [Fintype V] [LinearOrder V]
    (X : SimpleGraph V)
    (hV : 3 ≤ Fintype.card V)
    (hX : WilliamsonShmoys.HasPlanarDrawingOn X)
    (hDisconnected : ¬ X.Connected) :
    ∃ Z : SimpleGraph V,
      X ≤ Z ∧
      X.edgeSet.ncard < Z.edgeSet.ncard ∧
      WilliamsonShmoys.HasPlanarDrawingOn Z := by sorry
