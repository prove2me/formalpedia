-- Prove2me | Theorems.hex_f3.hex_62.Thm_WilliamsonShmoys_maximal_planar_supergraph_edge_count_c4011bda
-- name    : WilliamsonShmoys.maximal_planar_supergraph_edge_count_c4011bda
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T12:50:06.110973+00:00
-- url     : https://prove2.me/theorems/f3620a14-c88d-42d2-a5cd-efa52bee13c2
-- title:
--   A maximal drawable graph with at least three vertices has the planar edge count
-- statement:
--   A drawable simple graph on at least three vertices that is maximal among drawable graphs on the same vertex set has exactly three times the number of vertices minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_supergraph_edge_count_c4011bda
    {V : Type} [Fintype V] [LinearOrder V]
    (T : SimpleGraph V)
    (hT : WilliamsonShmoys.HasPlanarDrawingOn T)
    (hmax : ∀ S : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn S → T ≤ S → S ≤ T)
    (hCard : 3 ≤ Fintype.card V) :
    T.edgeSet.ncard + 6 = 3 * Fintype.card V := by sorry
