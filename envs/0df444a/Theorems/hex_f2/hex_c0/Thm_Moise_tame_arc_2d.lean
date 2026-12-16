-- Prove2me | Theorems.hex_f2.hex_c0.Thm_Moise_tame_arc_2d
-- name    : Moise.tame_arc_2d
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T18:52:23.128192+00:00
-- url     : https://prove2.me/theorems/f2c00c0c-c38f-5a18-85ae-e8d88f246d6f
-- title:
--   Tameness of topological arcs in $\mathbb{R}^2$
-- statement:
--   Let $\alpha : [0,1] \to \mathbb{R}^2$ be a continuous injective map. Then there exists a homeomorphism $h : \mathbb{R}^2 \to \mathbb{R}^2$ such that $h(\alpha(t)) = (t, 0)$ for all $t \in [0,1]$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 9, Problem 10 (p. 70) and Chapter 10, Theorem 4 (p. 72) & Theorem 8 (p. 76).

import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Moise

theorem tame_arc_2d (α : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2))
    (hα : Continuous α) (hinj : Function.Injective α) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ∀ t : Set.Icc (0 : ℝ) 1,
        h (α t) = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t.1, 0] := by sorry

end Moise
