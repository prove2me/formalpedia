-- Prove2me | Theorems.hex_f5.hex_0c.Thm_WilliamsonShmoys_maximal_planar_completion_edge_count__p2m_bb1eb53b_a90c_47ce_9dd0_93bdb2c805fc_a1
-- name    : WilliamsonShmoys.maximal_planar_completion_edge_count__p2m_bb1eb53b_a90c_47ce_9dd0_93bdb2c805fc_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-31T22:22:39.045517+00:00
-- url     : https://prove2.me/theorems/f50c5ba3-05f2-43c3-89bd-241d63b96a26
-- title:
--   Edge count of a maximal drawable graph
-- statement:
--   An inclusion-maximal drawable simple graph on at least three vertices has exactly 3n−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys
set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_completion_edge_count__p2m_bb1eb53b_a90c_47ce_9dd0_93bdb2c805fc_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (Y : SimpleGraph V)
    (hY : HasPlanarDrawingOn Y)
    (hmax : ∀ Z : SimpleGraph V, Y ≤ Z → HasPlanarDrawingOn Z → Z ≤ Y)
    (hcard : 3 ≤ Fintype.card V) :
    (letI : DecidableRel Y.Adj := Classical.decRel Y.Adj
     3 * Fintype.card V - 6 = Y.edgeFinset.card) := by sorry
