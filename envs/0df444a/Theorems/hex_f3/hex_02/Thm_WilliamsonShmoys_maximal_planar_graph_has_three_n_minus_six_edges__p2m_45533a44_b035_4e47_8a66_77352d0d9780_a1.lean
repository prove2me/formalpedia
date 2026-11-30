-- Prove2me | Theorems.hex_f3.hex_02.Thm_WilliamsonShmoys_maximal_planar_graph_has_three_n_minus_six_edges__p2m_45533a44_b035_4e47_8a66_77352d0d9780_a1
-- name    : WilliamsonShmoys_maximal_planar_graph_has_three_n_minus_six_edges__p2m_45533a44_b035_4e47_8a66_77352d0d9780_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T12:38:05.477208+00:00
-- url     : https://prove2.me/theorems/f302bffe-a312-4c80-ba34-5d3904b8242e
-- title:
--   Maximal planar graphs have exactly three n minus six edges
-- statement:
--   An inclusion-maximal simple planar graph on at least three vertices has exactly `3n - 6` edges. Maximality forces every face in a plane embedding to be triangular; Euler's formula and edge-face incidence then give the count.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
set_option autoImplicit false

theorem WilliamsonShmoys_maximal_planar_graph_has_three_n_minus_six_edges__p2m_45533a44_b035_4e47_8a66_77352d0d9780_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V) (hcard : 3 ≤ Fintype.card V)
    (hL : WilliamsonShmoys.HasPlanarDrawingOn L)
    (hMax : ∀ M : SimpleGraph V,
      L ≤ M → WilliamsonShmoys.HasPlanarDrawingOn M → M = L) :
    L.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
