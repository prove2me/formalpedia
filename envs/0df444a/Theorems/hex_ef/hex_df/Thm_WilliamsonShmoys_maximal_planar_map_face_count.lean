-- Prove2me | Theorems.hex_ef.hex_df.Thm_WilliamsonShmoys_maximal_planar_map_face_count
-- name    : WilliamsonShmoys.maximal_planar_map_face_count
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-25T22:50:35.632996+00:00
-- url     : https://prove2.me/theorems/efdf5041-995f-40b6-a9f8-46d1ac5b6a48
-- title:
--   Face count of a maximal planar triangular map
-- statement:
--   For a drawing-maximal simple planar graph with at least three vertices, any triangular map on `Fin m` has `m = 2|V| − 4`. The intended route is Euler’s formula for the spherical embedding, maximality’s planar edge count, and double-counting the map’s darts (three per face, two per edge). The map structure alone does not imply planarity, so the drawing and maximality hypotheses remain necessary.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_d1.hex_78.Def_WilliamsonShmoys_PlanarIndependentSetRAM
import Definitions.hex_6f.hex_5c.Def_WilliamsonShmoys_TriangularMap
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_planar_map_face_count
    {V : Type} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V)
    (hH : WilliamsonShmoys.HasPlanarDrawingOn H)
    (hV : 3 ≤ Fintype.card V)
    (hMax : ∀ K : SimpleGraph V, H ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K ≤ H)
    (m : Nat)
    (M : WilliamsonShmoys.TriangularMap H (Fin m)) :
    2 * Fintype.card V = m + 4 := by sorry
