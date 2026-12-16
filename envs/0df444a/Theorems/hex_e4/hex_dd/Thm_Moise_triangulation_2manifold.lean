-- Prove2me | Theorems.hex_e4.hex_dd.Thm_Moise_triangulation_2manifold
-- name    : Moise.triangulation_2manifold
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T18:47:48.189821+00:00
-- url     : https://prove2.me/theorems/e4dd6749-5c18-5e04-83f5-083ce89c0a9a
-- title:
--   Radó's triangulation theorem for 2-manifolds with boundary
-- statement:
--   Every topological $2$-manifold $M$ with boundary admits a triangulation by a Euclidean complex $K$ in $\mathbb{R}^5$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 8 (The triangulation theorem for 2-manifolds).

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra

namespace Moise

theorem triangulation_2manifold (M : Type*) [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary 2 M) :
    ∃ K : EuclideanComplex 5, Nonempty (K.polyhedron ≃ₜ M) := by sorry

end Moise
