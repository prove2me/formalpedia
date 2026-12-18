-- Prove2me | Theorems.hex_eb.hex_dc.Thm_UnionShapley_theorem_20
-- name    : UnionShapley.theorem_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:43.033268+00:00
-- url     : https://prove2.me/theorems/ebdce25e-b319-5350-8640-d27b169fdc43
-- title:
--   Theorem 20 — Union Shapley by inclusion-exclusion of Intersection Shapley
-- statement:
--   For every game and nonempty coalition $S$, Union Shapley equals the sum over every nonempty $T\subseteq S$ of $(-1)^{|T|-1}$ times the Intersection Shapley value of $T$.
--
--   Differences from the source:
--   - reading: every coalition S → every nonempty coalition S; reason: The two group values in the identity are defined only for nonempty assessed coalitions.
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Theorem 20, p. 16 (PDF 16)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Theorem 20, on the nonempty domain of the two group values. -/
theorem theorem_20 (N : Finset ℕ) (v : Game) (S : Finset ℕ) (hSN : S ⊆ N)
    (hS : S.Nonempty) :
    unionShapley N v S =
      ∑ T ∈ S.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (T.card - 1) * intersectionShapley N v T := by sorry

end UnionShapley
