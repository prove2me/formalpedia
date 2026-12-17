-- Prove2me | Theorems.hex_e0.hex_c6.Thm_Sublemma_MO_mo_435725
-- name    : Sublemma.MO.mo_435725
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:48.688385+00:00
-- url     : https://prove2.me/theorems/e0c61368-7101-5d03-9ef9-6c05fc45b460
-- title:
--   Reduced-cost edge elimination for symmetric travelling-salesperson tours
-- statement:
--   # Reduced-cost edge elimination for symmetric travelling-salesperson tours
--
--   Source: https://mathoverflow.net/questions/435725/traveling-salesperson-problem-algorithm
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   We verify a sufficient condition for safely eliminating an edge.
--   Vertex potentials lower-bound edge weights by the sum of the two
--   endpoint potentials. A reduced cost above the gap to a known tour
--   upper bound excludes that edge. The result applies to Hamilton
--   cycles by using their successor permutations.
-- source:
--   https://mathoverflow.net/questions/435725/traveling-salesperson-problem-algorithm

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_435725 : ∀ {V : Type} [Fintype V] (D : V → V → ℝ) (hD : ∀ x y, D x y = D y x) (p : V → ℝ) (hp : ∀ x y, p x + p y ≤ D x y) (U : ℝ) (u v : V) (hgap : U - 2 * (∑ x, p x) < D u v - p u - p v),
    ∀ σ : Equiv.Perm V, (∑ x, D x (σ x)) ≤ U → σ u ≠ v ∧ σ v ≠ u := by sorry
end Sublemma.MO
