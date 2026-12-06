-- Prove2me | Theorems.hex_e0.hex_98.Thm_ExoticFour_infinitely_many_exotic_smooth_structures
-- name    : ExoticFour.infinitely_many_exotic_smooth_structures
-- status  : Open
-- author  : @LG
-- created : 2026-12-05T22:15:01.670979+00:00
-- url     : https://prove2.me/theorems/e098ef7d-e6c4-546c-9d64-f1404e834732
-- title:
--   Every smooth $4$-manifold admits infinitely many exotic smooth structures
-- statement:
--   **It is expected that every smooth four manifold admits infinitely many exotic smooth structures.**
--
--   Precisely: let $M$ be a nonempty smooth $4$-manifold (without boundary). Then there exists a family of smooth $4$-manifolds $(X_n)_{n \in \mathbb{N}}$ such that
--
--   - each $X_n$ is homeomorphic to $M$;
--   - no $X_n$ is diffeomorphic to $M$;
--   - $X_m$ is not diffeomorphic to $X_n$ whenever $m \neq n$.
--
--   In words: every nonempty smooth four-manifold admits infinitely many pairwise non-diffeomorphic smooth structures beyond its own — infinitely many exotic smooth structures.
-- source:
--   Folklore conjecture on smooth structures on 4-manifolds; recorded in the discussion around the smooth Poincare conjecture, https://mathoverflow.net/questions/97464/how-to-tackle-the-smooth-poincare-conjecture ; see also Gompf--Stipsicz, 4-Manifolds and Kirby Calculus, AMS 1999, https://doi.org/10.1090/gsm/027

import Mathlib

open scoped Manifold ContDiff
open Metric

namespace ExoticFour

theorem infinitely_many_exotic_smooth_structures
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] (hM : Nonempty M) :
    ∃ (X : ℕ → Type) (_ : ∀ n, TopologicalSpace (X n))
      (_ : ∀ n, ChartedSpace (EuclideanSpace ℝ (Fin 4)) (X n))
      (_ : ∀ n, IsManifold (𝓡 4) ∞ (X n)),
      (∀ n, Nonempty (X n ≃ₜ M)) ∧
      (∀ n, IsEmpty (X n ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ M)) ∧
      ∀ m n, m ≠ n → IsEmpty (X m ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X n) := by
  sorry

end ExoticFour
