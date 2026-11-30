-- Prove2me | Theorems.hex_8d.hex_2f.Thm_RademacherWigner_trace_pow_two_mul_ge
-- name    : RademacherWigner.trace_pow_two_mul_ge
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T00:04:48.436508+00:00
-- url     : https://prove2.me/theorems/8d2f8933-db24-4e4a-a658-3a418436b288
-- title:
--   Deterministic lower bound for every even trace moment.
-- statement:
--   **Deterministic lower bound for every even trace moment.**  Power-mean convexity
--   applied to the eigenvalues, together with the exactly self-averaging second moment
--   `tr W² = N² - N`, gives `tr (W^(2k)) ≥ N (N-1)^k` for *every* realisation of the
--   ensemble.  Combined with `expect_trace_pow_le` this pins the even moments at order
--   `N^(k+1)`.
--
--   ```lean
--   theorem RademacherWigner.trace_pow_two_mul_ge(g : Config N) {k : ℕ} (hk : 1 ≤ k) (hN : 0 < N) :
--       (N : ℝ) * ((N : ℝ) - 1) ^ k ≤ ((W g) ^ (2 * k)).trace := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Probability/WignerMomentGrowth.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Probability/WignerMomentGrowth.lean#L314

-- Thm stub generated from Probability/WignerMomentGrowth.lean
import Mathlib
import Definitions.hex_4b.hex_4c.Def_Probability_WignerAllOrderParity
import Definitions.hex_30.hex_10.Def_Probability_WignerMomentGrowth
import Definitions.hex_45.hex_32.Def_Probability_WignerRademacherEnsemble
/-
Copyright (c) 2026 Harmonic. All rights reserved.
Released under Apache 2.0 license.

# Polynomial growth of every even moment: tightness of the empirical spectral law

`Probability.WignerAllOrderParity` reduces the computation of every trace moment of
the symmetric Rademacher ensemble to a count of *even closed walks* — loop-free
closed walks all of whose edge multiplicities are even — and proves that the odd
moments vanish identically.  This file supplies the missing quantitative half at
even order: an even closed walk of length `2k` can visit at most `k + 1` distinct
vertices, so there are at most `N^(k+1) (k+1)^(2k)` of them and

  `E [ tr (W ^ (2k)) ] ≤ N^(k+1) · (k+1)^(2k)`,
  `E [ (1/N) tr ((W/√N) ^ (2k)) ] ≤ (k+1)^(2k)`   (uniformly in `N`).

The structural core is graph-theoretic and is proved from scratch here:

* `RademacherWigner.card_visited_le` — along any walk, the number of vertices
  visited never exceeds `1 +` the number of distinct edges used (a spanning-tree
  bound, proved by induction on the length of the walk);
* `RademacherWigner.card_edgesUsed_le` — if every edge multiplicity is even, then
  twice the number of distinct edges is at most the length of the walk;
* `RademacherWigner.card_visited_le_of_even` — combining the two, an even closed
  walk of `2k` steps visits at most `k + 1` vertices;
* `RademacherWigner.card_bounded_image_le` — a function `Fin n → Fin N` whose image
  has at most `r` elements is determined by an `r`-element subset together with a
  map into it, giving at most `N^r · r^n` such functions.

Uniform boundedness of all normalised moments is exactly the tightness input of the
moment method: together with `expect_trace_pow_odd` it says that the expected
empirical spectral distribution of `W/√N` has moments that neither blow up nor
oscillate with `N`, at *every* order.
-/

open Matrix BigOperators Finset

open RademacherWigner

variable {N : ℕ}

/-! ### Vertices and edges visited by a walk -/










/-! ### Counting functions with a small image -/


/-! ### From the `Fin`-indexed encoding of a closed walk to a periodic `ℕ`-walk -/








/-! ### The count of even closed walks, and the moment bound -/




/-! ### A matching deterministic lower bound -/

theorem RademacherWigner.trace_pow_two_mul_ge(g : Config N) {k : ℕ} (hk : 1 ≤ k) (hN : 0 < N) :
    (N : ℝ) * ((N : ℝ) - 1) ^ k ≤ ((W g) ^ (2 * k)).trace := by sorry
