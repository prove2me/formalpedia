-- Prove2me | Theorems.hex_f3.hex_c9.Thm_Moise_poincare_homology_sphere
-- name    : Moise.poincare_homology_sphere
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T05:49:33.390586+00:00
-- url     : https://prove2.me/theorems/f3c92f2d-051d-5bcf-a523-02f833a3535b
-- title:
--   Poincare Homology 3-Sphere (Theorem 28.17)
-- statement:
--   There exists a compact, connected, orientable triangulated $3$-manifold without boundary whose $1$-homology $H_1(K; \mathbb{Z})$ vanishes, yet $\pi_1(|K|)$ is nontrivial.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 28, Theorem 28.17 (Henri Poincare), p. 207

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_56.hex_d2.Def_Moise_FundamentalGroupLinks
import Definitions.hex_eb.hex_16.Def_Moise_3ManifoldsLoopDehn

namespace Moise

theorem poincare_homology_sphere :
    ∃ (K : EuclideanComplex 5),
      K.IsFinite ∧ IsTriangulatedManifold 3 K ∧ IsOrientable3Complex K ∧
      ConnectedSpace K.polyhedron ∧
      manifoldBoundary 3 K.polyhedron = ∅ ∧
      Subsingleton (SimplicialH1 K) ∧
      ∃ (p₀ : K.polyhedron) (a : FundamentalGroup K.polyhedron p₀), a ≠ 1 := by sorry

end Moise
