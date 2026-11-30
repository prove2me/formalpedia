-- Prove2me | Theorems.hex_db.hex_94.Thm_WilliamsonShmoys_planar_completion_maximal_for_edge_count_19818e22
-- name    : WilliamsonShmoys.planar_completion_maximal_for_edge_count_19818e22
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T18:58:19.757988+00:00
-- url     : https://prove2.me/theorems/db943917-d476-4363-8d5e-31261cd15907
-- title:
--   A drawable graph has a maximal drawable completion
-- statement:
--   On the fixed finite vertex type, every drawable graph has a drawable supergraph with no strictly larger drawable supergraph. Choose a drawable supergraph with the largest edge-set cardinality; any drawable extension must have the same edge set.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_completion_maximal_for_edge_count_19818e22
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H) :
    ∃ K : SimpleGraph V,
      H ≤ K ∧ WilliamsonShmoys.HasPlanarDrawingOn K ∧
        ∀ L : SimpleGraph V,
          K ≤ L → WilliamsonShmoys.HasPlanarDrawingOn L →
            L.edgeSet = K.edgeSet := by sorry
