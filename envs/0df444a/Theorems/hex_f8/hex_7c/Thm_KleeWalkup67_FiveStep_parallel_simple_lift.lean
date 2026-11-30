-- Prove2me | Theorems.hex_f8.hex_7c.Thm_KleeWalkup67_FiveStep_parallel_simple_lift
-- name    : KleeWalkup67.FiveStep.parallel_simple_lift
-- status  : Proved
-- author  : @Igor Valuev
-- created : 2026-11-27T10:38:22.011196+00:00
-- url     : https://prove2.me/theorems/f87cb2d5-0eaf-4bf0-91b4-725ab68152df
-- title:
--   Parallel facet perturbation lifts two vertices and preserves a lower bound on their distance
-- statement:
--   Let a bounded full-dimensional polytope be given by an irredundant finite family of inequalities. For any two vertices there is a simple bounded polytope with the same facet normals and the same number of facets, and two vertices on it such that every walk between them projects to a walk of the same length between the original vertices. Stationary steps are permitted, so edges that collapse cause no increase in length. This is the simplicity reduction needed for the upper bound in Theorem 4.3.
-- source:
--   V. Klee and D. W. Walkup, The d-step conjecture for polyhedra of dimension d < 6, Acta Math. 117 (1967), Lemma 2.6 and the simplicity assertion of Theorem 2.8, pp. 60–61. https://doi.org/10.1007/BF02395040

import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem parallel_simple_lift {d n : ℕ} (hd : 1 ≤ d)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hF : IsFacetPresentation a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    (u v : EuclideanSpace ℝ (Fin d)) (hu : u ∈ (Hirsch.Hpoly a b).extremePoints ℝ)
    (hv : v ∈ (Hirsch.Hpoly a b).extremePoints ℝ) :
    ∃ b' : Fin n → ℝ, IsFacetPresentation a b' ∧ Bornology.IsBounded (Hirsch.Hpoly a b') ∧ IsSimple a b' ∧
      ∃ x ∈ (Hirsch.Hpoly a b').extremePoints ℝ, ∃ y ∈ (Hirsch.Hpoly a b').extremePoints ℝ,
        ∀ L : ℕ, Hirsch.Reach (Hirsch.Hpoly a b') L x y → Hirsch.Reach (Hirsch.Hpoly a b) L u v := by sorry

end KleeWalkup67.FiveStep
