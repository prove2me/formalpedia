-- Prove2me | Theorems.hex_fd.hex_38.Thm_WilliamsonShmoys_planar_edge_count_upper_v10
-- name    : WilliamsonShmoys.planar_edge_count_upper_v10
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T22:53:17.471911+00:00
-- url     : https://prove2.me/theorems/fd38eb17-7490-427d-8313-b36266921e03
-- title:
--   Planar simple graph edge-count upper bound
-- statement:
--   Every drawable simple graph on at least three vertices has at most 3|V| − 6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_edge_count_upper_v10 {V : Type} [Fintype V] [LinearOrder V] (M : SimpleGraph V) (hV : 3 <= Fintype.card V) (hM : WilliamsonShmoys.HasPlanarDrawingOn M) : M.edgeSet.ncard + 6 <= 3 * Fintype.card V := by sorry
