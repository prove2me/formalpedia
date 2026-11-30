-- Prove2me | Theorems.hex_ff.hex_59.Thm_WilliamsonShmoys_maximal_drawable_edge_count_strict_augmentation
-- name    : WilliamsonShmoys.maximal_drawable_edge_count_strict_augmentation
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T15:26:57.670044+00:00
-- url     : https://prove2.me/theorems/ff597491-cc12-411d-9af9-560bd35a7f78
-- title:
--   Augmenting a drawable graph below the planar edge bound
-- statement:
--   If a drawable simple graph on at least three vertices falls strictly below the maximal planar edge count, it has a strict drawable supergraph on the same vertices.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.maximal_drawable_edge_count_strict_augmentation {V : Type} [Fintype V] [LinearOrder V] (T : SimpleGraph V) (hTdraw : WilliamsonShmoys.HasPlanarDrawingOn T) (hCard : 3 ≤ Fintype.card V) (hSparse : T.edgeSet.ncard + 6 < 3 * Fintype.card V) : ∃ U : SimpleGraph V, T ≤ U ∧ U ≠ T ∧ WilliamsonShmoys.HasPlanarDrawingOn U := by sorry
