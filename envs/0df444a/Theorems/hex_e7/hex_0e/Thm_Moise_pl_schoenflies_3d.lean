-- Prove2me | Theorems.hex_e7.hex_0e.Thm_Moise_pl_schoenflies_3d
-- name    : Moise.pl_schoenflies_3d
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:24:40.494201+00:00
-- url     : https://prove2.me/theorems/e70eb4c8-737d-5529-8d4f-02920ba7198b
-- title:
--   PL Schoenflies Theorem in R^3 (Theorem 17.12)
-- statement:
--   Let $S$ be a finite Euclidean complex in $\mathbb{R}^3$ whose polyhedron $|S|$ is homeomorphic to $S^2$, and let $W \subseteq \mathbb{R}^3$ be an open convex set containing $|S|$. Then there exist triangulations $K_1, K_2$ of $\mathbb{R}^3$ and a PL homeomorphism $f : |K_1| \simeq_t |K_2|$ fixing $\mathbb{R}^3 \setminus W$ pointwise such that $f(|S|)$ is the boundary of the standard $3$-simplex.
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 17, Theorem 17.12, p. 122

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Hull
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex

namespace Moise

theorem pl_schoenflies_3d (S : EuclideanComplex 3) (hfin : S.IsFinite)
    (hS2 : Nonempty (S.polyhedron ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (W : Set (EuclideanSpace ℝ (Fin 3))) (hW_open : IsOpen W) (hW_conv : Convex ℝ W)
    (hSW : S.polyhedron ⊆ W) :
    ∃ (K₁ K₂ : EuclideanComplex 3),
      K₁.polyhedron = Set.univ ∧ K₂.polyhedron = Set.univ ∧
      ∃ f : K₁.polyhedron ≃ₜ K₂.polyhedron,
        IsPLHomeomorph K₁ K₂ f ∧
        (∀ x : K₁.polyhedron, x.1 ∉ W → (f x).1 = x.1) ∧
        Subtype.val '' (f '' (Subtype.val ⁻¹' S.polyhedron)) =
          frontier (convexHull ℝ
            ({(0 : EuclideanSpace ℝ (Fin 3)),
              (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0],
              (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0],
              (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1]} : Set (EuclideanSpace ℝ (Fin 3)))) := by sorry

end Moise
