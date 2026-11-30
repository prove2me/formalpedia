-- Prove2me | Theorems.hex_e1.hex_b5.Thm_WilliamsonShmoys_planarDrawingOn_augment_to_maximal_edge_count
-- name    : WilliamsonShmoys.planarDrawingOn_augment_to_maximal_edge_count
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T09:07:08.513367+00:00
-- url     : https://prove2.me/theorems/e1b54b32-b139-4afa-94ad-d54fb86d0afa
-- title:
--   Augment a planar drawing to the maximal planar edge count
-- statement:
--   Any graph with a planar drawing on at least three vertices has a planar supergraph on the same vertex type whose edge count is exactly 3|V|−6.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planarDrawingOn_augment_to_maximal_edge_count
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hM : WilliamsonShmoys.HasPlanarDrawingOn M)
    (hV : 3 ≤ Fintype.card V) :
    ∃ N : SimpleGraph V,
      M.edgeSet ⊆ N.edgeSet ∧
      WilliamsonShmoys.HasPlanarDrawingOn N ∧
      N.edgeSet.ncard = 3 * Fintype.card V - 6 := by sorry
