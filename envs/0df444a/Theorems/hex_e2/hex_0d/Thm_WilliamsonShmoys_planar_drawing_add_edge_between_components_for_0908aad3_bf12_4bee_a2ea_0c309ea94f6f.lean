-- Prove2me | Theorems.hex_e2.hex_0d.Thm_WilliamsonShmoys_planar_drawing_add_edge_between_components_for_0908aad3_bf12_4bee_a2ea_0c309ea94f6f
-- name    : WilliamsonShmoys.planar_drawing_add_edge_between_components_for_0908aad3_bf12_4bee_a2ea_0c309ea94f6f
-- status  : Disproved
-- author  : @Eyal1990
-- created : 2026-10-28T09:01:42.708864+00:00
-- url     : https://prove2.me/theorems/e20d7376-b2e1-43ca-b455-24e228a2aa20
-- title:
--   Add a drawable edge between components
-- statement:
--   A finite drawable disconnected graph has a drawable supergraph on the same vertices with an edge between vertices that were in different components.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

set_option autoImplicit false

theorem WilliamsonShmoys.planar_drawing_add_edge_between_components_for_0908aad3_bf12_4bee_a2ea_0c309ea94f6f
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V)
    (hdraw : HasPlanarDrawingOn G)
    (hnc : ¬ G.Connected) :
    ∃ H : SimpleGraph V, G ≤ H ∧ HasPlanarDrawingOn H ∧
      ∃ u v : V, ¬ G.Reachable u v ∧ H.Adj u v := by sorry
