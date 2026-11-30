-- Prove2me | Theorems.hex_f3.hex_d5.Thm_WilliamsonShmoys_maximal_planar_lower_bound__p2m_f02ef8ad_5db5_4334_91a0_6b5d944fa80f_a1
-- name    : WilliamsonShmoys.maximal_planar_lower_bound__p2m_f02ef8ad_5db5_4334_91a0_6b5d944fa80f_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T12:06:12.037976+00:00
-- url     : https://prove2.me/theorems/f3d5ae7b-e757-4e01-bdda-63180755b949
-- title:
--   Maximal planar graph edge lower bound
-- statement:
--   An inclusion-maximal finite planar simple graph with at least three vertices has at least 3|V|−6 edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_lower_bound__p2m_f02ef8ad_5db5_4334_91a0_6b5d944fa80f_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K)
    (hV : 3 ≤ Fintype.card V)
    (hmax : ∀ L : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn L →
      K.edgeSet ⊆ L.edgeSet →
      L.edgeSet ⊆ K.edgeSet) :
    3 * Fintype.card V ≤ K.edgeSet.ncard + 6 := by sorry
