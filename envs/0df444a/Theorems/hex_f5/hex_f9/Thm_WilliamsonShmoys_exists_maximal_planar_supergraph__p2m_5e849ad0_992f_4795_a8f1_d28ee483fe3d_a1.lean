-- Prove2me | Theorems.hex_f5.hex_f9.Thm_WilliamsonShmoys_exists_maximal_planar_supergraph__p2m_5e849ad0_992f_4795_a8f1_d28ee483fe3d_a1
-- name    : WilliamsonShmoys.exists_maximal_planar_supergraph__p2m_5e849ad0_992f_4795_a8f1_d28ee483fe3d_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-30T04:42:35.865202+00:00
-- url     : https://prove2.me/theorems/f5f967d4-e196-4ff7-90a4-42589932041e
-- title:
--   Every drawable graph has a maximal drawable supergraph
-- statement:
--   For any finite ordered vertex type and drawable graph K, there is a drawable supergraph L on the same vertex type such that no strictly larger drawable graph on that type contains L. This isolates the finite maximality step; it does not assert a particular edge count.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.exists_maximal_planar_supergraph__p2m_5e849ad0_992f_4795_a8f1_d28ee483fe3d_a1 {V : Type} [Fintype V] [LinearOrder V] (K : SimpleGraph V) (hDraw : WilliamsonShmoys.HasPlanarDrawingOn K) : ∃ L : SimpleGraph V, K ≤ L ∧ WilliamsonShmoys.HasPlanarDrawingOn L ∧ ∀ M : SimpleGraph V, L ≤ M → WilliamsonShmoys.HasPlanarDrawingOn M → M = L := by sorry
