-- Prove2me | Theorems.hex_f0.hex_f3.Thm_WilliamsonShmoys_simple_planar_edge_bound__p2m_034f5ef2_6768_4eb9_83c3_8c1c8d5ce02b_a2
-- name    : WilliamsonShmoys.simple_planar_edge_bound__p2m_034f5ef2_6768_4eb9_83c3_8c1c8d5ce02b_a2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T12:17:12.623268+00:00
-- url     : https://prove2.me/theorems/f0f39874-5ae5-48cf-ae7d-0d6801141c64
-- title:
--   Simple planar edge bound
-- statement:
--   A finite simple graph with a crossing-free drawing on at least three vertices has at most 3n − 6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib

open WilliamsonShmoys

theorem WilliamsonShmoys.simple_planar_edge_bound__p2m_034f5ef2_6768_4eb9_83c3_8c1c8d5ce02b_a2
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : HasPlanarDrawingOn H)
    (hcard : 3 ≤ Fintype.card V) :
    H.edgeFinset.card + 6 ≤ 3 * Fintype.card V := by sorry
