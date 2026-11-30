-- Prove2me | Theorems.hex_ee.hex_19.Thm_WilliamsonShmoys_planar_edge_upper_bound__p2m_6400a378_148c_4107_bf45_1bb685620500_a2
-- name    : WilliamsonShmoys.planar_edge_upper_bound__p2m_6400a378_148c_4107_bf45_1bb685620500_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T16:48:36.291996+00:00
-- url     : https://prove2.me/theorems/ee19bce3-aed2-4043-9cb4-9bf993438165
-- title:
--   Euler upper bound for a finite planar drawing
-- statement:
--   Any graph with the specified crossing-free drawing on at least three finite ordered vertices has at most three times the number of vertices minus six edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys

theorem WilliamsonShmoys.planar_edge_upper_bound__p2m_6400a378_148c_4107_bf45_1bb685620500_a2
    {V : Type} [Fintype V] [LinearOrder V]
    (T : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (hT : HasPlanarDrawingOn T) :
    (letI : DecidableRel T.Adj := Classical.decRel T.Adj
     T.edgeFinset.card ≤ 3 * Fintype.card V - 6) := by sorry
