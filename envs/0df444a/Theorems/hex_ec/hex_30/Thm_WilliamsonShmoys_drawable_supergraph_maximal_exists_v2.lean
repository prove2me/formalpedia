-- Prove2me | Theorems.hex_ec.hex_30.Thm_WilliamsonShmoys_drawable_supergraph_maximal_exists_v2
-- name    : WilliamsonShmoys.drawable_supergraph_maximal_exists_v2
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-27T20:54:08.631823+00:00
-- url     : https://prove2.me/theorems/ec308c8b-4a85-4b7c-9d56-bea60658f58e
-- title:
--   A drawable supergraph maximal under inclusion exists
-- statement:
--   Every drawable graph on a finite ordered vertex type has a drawable supergraph maximal under inclusion among drawable graphs on that vertex type. The proof selects a graph with maximal edge count from the finite, nonempty set of drawable supergraphs.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn

open WilliamsonShmoys

set_option autoImplicit false

theorem WilliamsonShmoys.drawable_supergraph_maximal_exists_v2
    {V : Type} [Fintype V] [LinearOrder V] (T : SimpleGraph V)
    (hdraw : WilliamsonShmoys.HasPlanarDrawingOn T) :
    ∃ U : SimpleGraph V, T ≤ U ∧ WilliamsonShmoys.HasPlanarDrawingOn U ∧
      ∀ W : SimpleGraph V, U ≤ W → WilliamsonShmoys.HasPlanarDrawingOn W → W = U := by sorry
