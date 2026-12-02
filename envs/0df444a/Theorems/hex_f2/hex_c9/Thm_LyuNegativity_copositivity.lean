-- Prove2me | Theorems.hex_f2.hex_c9.Thm_LyuNegativity_copositivity
-- name    : LyuNegativity.copositivity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T17:56:14.710344+00:00
-- url     : https://prove2.me/theorems/f2c9beff-410d-56b5-8587-df81d9b76c63
-- title:
--   Row dominance implies copositivity
-- statement:
--   If $M$ is a real symmetric matrix such that $M_{ii}+\sum_{j\in S}M_{ij}\ge0$ for every row $i$ and every set $S$ of indices other than $i$, then $t^TMt=\sum_{i,j}t_it_jM_{ij}\ge0$ for every vector $t$ with nonnegative entries.
-- source:
--   L. Lyu, Quantum Negativity Is Monogamous, arXiv:2611.40361v1 (30 Nov 2026), https://arxiv.org/abs/2611.40361 p. 3, Proof of Theorem 1 (copositivity step)

import Definitions.hex_20.hex_af.Def_LyuNegativity_Defs
import Mathlib

open Matrix Finset
open scoped ComplexOrder

namespace LyuNegativity
theorem copositivity {n : Type*} [Fintype n] [DecidableEq n]
    (M : n → n → ℝ) (hsym : ∀ i j, M i j = M j i)
    (hrow : ∀ i (S : Finset n), i ∉ S → 0 ≤ M i i + ∑ j ∈ S, M i j)
    (t : n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    0 ≤ ∑ i, ∑ j, t i * t j * M i j := by sorry
end LyuNegativity
