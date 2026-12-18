-- Prove2me | Theorems.hex_fa.hex_82.Thm_UnionShapley_proposition_7
-- name    : UnionShapley.proposition_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:30.532773+00:00
-- url     : https://prove2.me/theorems/fa8212a5-e857-5385-baed-9070f4b2f43e
-- title:
--   Proposition 7 — Linearity iff dividend-weight representation
-- statement:
--   A group value is linear if and only if, on every finite player set, it is a real linear combination of all nonempty-coalition dividends with arbitrary weights depending on the assessed and dividend coalitions.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Proposition 7, p. 10 (PDF 10)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 7. -/
theorem proposition_7 (φ : GroupValue) :
    GroupLinearity φ ↔
      ∀ N : Finset ℕ, ∃ p : Finset ℕ → Finset ℕ → ℝ,
        ∀ (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
          φ N v S = ∑ T ∈ N.powerset.filter Finset.Nonempty, p S T * dividend v T := by sorry

end UnionShapley
