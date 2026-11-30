-- Prove2me | Theorems.hex_e1.hex_5f.Thm_WilliamsonShmoys_maximal_planar_edge_lower_bound__p2m_dc18341a_a219_427c_98ac_62a72970a5ea_a6
-- name    : WilliamsonShmoys.maximal_planar_edge_lower_bound__p2m_dc18341a_a219_427c_98ac_62a72970a5ea_a6
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T06:58:33.419982+00:00
-- url     : https://prove2.me/theorems/e15f7e2c-ce0e-4996-9963-e731b96f551d
-- title:
--   Maximal planar graph edge lower bound
-- statement:
--   For a finite drawable graph with at least three vertices that is maximal among drawable supergraphs on the same vertices, its edge count is at least three times the vertex count minus six.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_edge_lower_bound__p2m_dc18341a_a219_427c_98ac_62a72970a5ea_a6
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V) (hL : HasPlanarDrawingOn L)
    (hMax : ∀ M : SimpleGraph V, Set.Subset L.edgeSet M.edgeSet →
      HasPlanarDrawingOn M → Set.Subset M.edgeSet L.edgeSet)
    (hCard : 3 ≤ Fintype.card V) :
    3 * Fintype.card V ≤ L.edgeSet.ncard + 6 := by sorry
