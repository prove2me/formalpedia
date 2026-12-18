-- Prove2me | Theorems.hex_e0.hex_7b.Thm_UnionShapley_proposition_18
-- name    : UnionShapley.proposition_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:46.500739+00:00
-- url     : https://prove2.me/theorems/e07ba555-c64e-5976-b75c-ae25a3d2f4b5
-- title:
--   Proposition 18 — characterization of coalition-size-scaled Intersection Shapley
-- statement:
--   Coalition size times Intersection Shapley is the unique value satisfying Linearity, Symmetry, Dummifying Player, Weak Monotonicity, Null Player Out, Singleton-Efficiency, and Group Proportionality.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Proposition 18, p. 16 (PDF 16)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 18. -/
theorem proposition_18 :
    UniqueValue scaledIntersectionShapley (fun φ =>
      GroupLinearity φ ∧ GroupSymmetry φ ∧ DummifyingPlayer φ ∧
      WeakMonotonicity φ ∧ GroupNullOut φ ∧ SingletonEfficiency φ ∧
      GroupProportionality φ) := by sorry

end UnionShapley
