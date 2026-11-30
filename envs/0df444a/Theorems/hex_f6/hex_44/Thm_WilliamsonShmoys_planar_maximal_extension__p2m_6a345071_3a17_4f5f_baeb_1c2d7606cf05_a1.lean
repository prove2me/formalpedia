-- Prove2me | Theorems.hex_f6.hex_44.Thm_WilliamsonShmoys_planar_maximal_extension__p2m_6a345071_3a17_4f5f_baeb_1c2d7606cf05_a1
-- name    : WilliamsonShmoys.planar_maximal_extension__p2m_6a345071_3a17_4f5f_baeb_1c2d7606cf05_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-11-01T02:55:11.482403+00:00
-- url     : https://prove2.me/theorems/f64459d7-7251-49f4-9ea8-79e0067ef8da
-- title:
--   Finite maximal drawable extension
-- statement:
--   Every drawable graph on a finite vertex type is contained in a drawable graph maximal under inclusion among drawable supergraphs on that same vertex type.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.planar_maximal_extension__p2m_6a345071_3a17_4f5f_baeb_1c2d7606cf05_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K) :
    ∃ H : SimpleGraph V,
      K ≤ H ∧
      WilliamsonShmoys.HasPlanarDrawingOn H ∧
      ∀ J : SimpleGraph V, H ≤ J → WilliamsonShmoys.HasPlanarDrawingOn J → J ≤ H := by
  sorry
