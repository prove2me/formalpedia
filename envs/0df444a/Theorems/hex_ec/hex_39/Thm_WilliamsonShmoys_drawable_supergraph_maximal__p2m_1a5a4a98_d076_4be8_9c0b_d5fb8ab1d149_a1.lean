-- Prove2me | Theorems.hex_ec.hex_39.Thm_WilliamsonShmoys_drawable_supergraph_maximal__p2m_1a5a4a98_d076_4be8_9c0b_d5fb8ab1d149_a1
-- name    : WilliamsonShmoys.drawable_supergraph_maximal__p2m_1a5a4a98_d076_4be8_9c0b_d5fb8ab1d149_a1
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-10-29T07:06:31.955991+00:00
-- url     : https://prove2.me/theorems/ec398086-0bfe-436e-a621-851f0b325bf4
-- title:
--   Existence of an inclusion-maximal drawable supergraph
-- statement:
--   Every drawable finite graph has a drawable supergraph on the same vertices that is maximal under inclusion among drawable supergraphs.
-- source:
--   David P. Williamson and David B. Shmoys, The Design of Approximation Algorithms, Cambridge University Press, 2011, author electronic manuscript, Section 10.2, proof of Theorem 10.11, pp. 270-272. https://doi.org/10.1017/CBO9780511921735. Bounded tree-width of the pieces: Robertson–Seymour (planar graphs of radius r have tree-width at most 3r+1) / Bodlaender (k-outerplanar graphs have tree-width at most 3k-1).

import Mathlib
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
set_option autoImplicit false

theorem WilliamsonShmoys.drawable_supergraph_maximal__p2m_1a5a4a98_d076_4be8_9c0b_d5fb8ab1d149_a1
    {V : Type} [Fintype V] [LinearOrder V]
    (M : SimpleGraph V)
    (hDraw : WilliamsonShmoys.HasPlanarDrawingOn M) :
    ∃ N : SimpleGraph V,
      M ≤ N ∧ WilliamsonShmoys.HasPlanarDrawingOn N ∧
        ∀ P : SimpleGraph V,
          N ≤ P → WilliamsonShmoys.HasPlanarDrawingOn P → P = N := by
  sorry
