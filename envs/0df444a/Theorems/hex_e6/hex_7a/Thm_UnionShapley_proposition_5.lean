-- Prove2me | Theorems.hex_e6.hex_7a.Thm_UnionShapley_proposition_5
-- name    : UnionShapley.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:44.00982+00:00
-- url     : https://prove2.me/theorems/e67a6448-cc9d-538c-8565-16b8b605f5f0
-- title:
--   Proposition 5 — Potential values as Union Shapley values of derived games
-- statement:
--   Every Potential group value equals the Union Shapley value of the derived game whose worth at a coalition is the sum of that coalition's singleton group values in its restricted subgame.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Proposition 5, p. 9 (PDF 9)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 5. -/
theorem proposition_5 (φ : GroupValue) (hφ : IsPotential φ) :
    ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
      φ N v S = unionShapley N (derivedSingletonGame φ v) S := by sorry

end UnionShapley
