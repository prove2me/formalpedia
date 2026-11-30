-- Prove2me | Theorems.hex_fc.hex_34.Thm_WilliamsonShmoys_maximal_planar_supergraph_edge_count_euler_lower_bound
-- name    : WilliamsonShmoys.maximal_planar_supergraph_edge_count_euler_lower_bound
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T06:47:34.47845+00:00
-- url     : https://prove2.me/theorems/fc3426f3-9558-415f-9b1c-8f4fdb37ece7
-- title:
--   Maximality lower bound for planar graph edge counts
-- statement:
--   A planar graph on at least three vertices that is maximal among planar supergraphs on the same vertex type has at least 3n−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_supergraph_edge_count_euler_lower_bound
    {V : Type} [Fintype V] [LinearOrder V]
    (X : SimpleGraph V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn X)
    (hmax : ∀ Y : SimpleGraph V, WilliamsonShmoys.HasPlanarDrawingOn Y →
      (∀ u v, X.Adj u v → Y.Adj u v) → Y = X)
    (hCard : 3 ≤ Fintype.card V) :
    3 * Fintype.card V ≤ X.edgeSet.ncard + 6 := by sorry
