-- Prove2me | Theorems.hex_e7.hex_11.Thm_Moise_polyhedral_sphere_in_shell
-- name    : Moise.polyhedral_sphere_in_shell
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T09:24:36.032793+00:00
-- url     : https://prove2.me/theorems/e711a8f1-4623-5e58-b12b-db9b12e1219f
-- title:
--   Polyhedral 2-Sphere in a Spherical Shell (Theorem 30.4)
-- statement:
--   Every spherical shell $X \subseteq \mathbb{R}^3$ contains a finite polyhedral $2$-sphere $|K|$ in its interior separating the two boundary spheres of $X$ in $\mathbb{R}^3$.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 30, Theorem 30.4, p. 216

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_c2.hex_fa.Def_Moise_PLApprox3D

namespace Moise

theorem polyhedral_sphere_in_shell
    (X : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Icc (0 : ℝ) 1 ≃ₜ X) :
    ∃ (K : EuclideanComplex 3),
      K.IsFinite ∧
      Nonempty (K.polyhedron ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      K.polyhedron ⊆ Subtype.val '' (φ '' {p | 0 < p.2.1 ∧ p.2.1 < 1}) ∧
      SeparatesIn K.polyhedron
        (Subtype.val '' (φ '' {p | p.2.1 = 0}))
        (Subtype.val '' (φ '' {p | p.2.1 = 1})) := by sorry

end Moise
