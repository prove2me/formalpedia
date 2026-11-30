-- Prove2me | Theorems.hex_f0.hex_4d.Thm_WilliamsonShmoys_maximal_planar_edge_count_lower_bound_for_triangulation_extension_v2_0463fea4
-- name    : WilliamsonShmoys.maximal_planar_edge_count_lower_bound_for_triangulation_extension_v2_0463fea4
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-26T12:14:47.94272+00:00
-- url     : https://prove2.me/theorems/f04d840b-b26d-45b5-9c74-8ec43876cddc
-- title:
--   Maximal drawable graph edge lower bound for triangulation extension
-- statement:
--   A drawable finite simple graph on at least three vertices that is maximal under drawable edge inclusion has at least `3|V| - 6` edges.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

open WilliamsonShmoys

theorem WilliamsonShmoys.maximal_planar_edge_count_lower_bound_for_triangulation_extension_v2_0463fea4
    {V : Type} [Fintype V] [LinearOrder V]
    (R : SimpleGraph V)
    (hCard : 3 <= Fintype.card V)
    (hR : WilliamsonShmoys.HasPlanarDrawingOn R)
    (hmax : forall S : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn S ->
      Set.Subset R.edgeSet S.edgeSet ->
      S.edgeSet = R.edgeSet) :
    3 * Fintype.card V <= R.edgeSet.ncard + 6 := by sorry
