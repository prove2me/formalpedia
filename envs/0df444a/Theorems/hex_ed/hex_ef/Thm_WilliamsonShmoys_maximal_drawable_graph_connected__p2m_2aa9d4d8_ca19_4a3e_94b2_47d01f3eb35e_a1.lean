-- Prove2me | Theorems.hex_ed.hex_ef.Thm_WilliamsonShmoys_maximal_drawable_graph_connected__p2m_2aa9d4d8_ca19_4a3e_94b2_47d01f3eb35e_a1
-- name    : WilliamsonShmoys.maximal_drawable_graph_connected__p2m_2aa9d4d8_ca19_4a3e_94b2_47d01f3eb35e_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-28T18:26:28.707389+00:00
-- url     : https://prove2.me/theorems/edef7c40-3af7-4dfb-a988-ccba8165ed88
-- title:
--   Maximal drawable graphs are connected
-- statement:
--   A drawable graph that is maximal among drawable graphs on the same vertex type, with at least three vertices, is connected. This is the remaining topological step: if disconnected, a new edge between components can be drawn without crossings, contradicting maximality.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

set_option autoImplicit false

theorem WilliamsonShmoys.maximal_drawable_graph_connected__p2m_2aa9d4d8_ca19_4a3e_94b2_47d01f3eb35e_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (L : SimpleGraph V)
    (hL : WilliamsonShmoys.HasPlanarDrawingOn L)
    (hMax : ∀ M : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn M → L ≤ M → L = M)
    (hCard : 3 ≤ Fintype.card V) :
    L.Connected := by sorry
