-- Prove2me | Theorems.hex_ee.hex_cf.Thm_ColourApproxDecode_lemma_11
-- name    : ColourApproxDecode.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:22.166165+00:00
-- url     : https://prove2.me/theorems/eecf9528-34f2-5b9f-a386-bdd9bf706413
-- title:
--   Lemma 11 — under a uniformly random offset the expected cost of fixing an error is at most $22\log L/(3M)$
-- statement:
--   Let $x$ be an error, $L=2^\ell$ and $M$ a power of two. If the offset of the rhombus-tree is chosen uniformly at random in $[-L]\times[-L]$, the expected cost of fixing $x$ is at most $22\log L/(3M)$ (logarithm base 2). The cost of fixing $x$ for an offset is $11L/(3\cdot2^iM)$ if $x$ is forbidden at some level, $i$ the least level at which $x$ is a boundary error, and $0$ otherwise.
--
--   Differences from the source:
--   - reading: cost uses the 'minimum forbidden level' (p. 9) → cost uses the minimum boundary level; reason: Lemma 10, whose bound defines the cost, uses the minimum boundary level; by Lemma 5 a forbidden error is forbidden at its minimum boundary level, so the two agree
--   - encoding: expected cost under a random offset, = O(log L/M) → the average of the cost over the L² offsets of [−L] × [−L] is at most 22·logb 2 L/(3M); reason: uniform choice of the offset; the O-term restates the explicit bound
--   - reading: level-i portal error = boundary error with all of its checks in level-i portal tiles (p. 5) → only the nodes of the error inside R₀ must lie in portal tiles; nodes outside R₀ are in no rhombus and unconstrained; reason: boundary convention at R₀'s outer boundary, from the paper: p. 5 says that when a rhombus has fewer than M tiles per side 'all boundary errors are portal errors', and the proof of Lemma 10 (p. 9) says a rhombus with a forbidden error has M + 1 portal tiles per side; under the literal reading an error crossing R₀'s outer boundary would be forbidden for every M (e.g. L = 4, M = 64, offset (−1,−1), the down face at (−2,2)), and Lemma 10's bound 11L/(3·2^i·M) < 1 would then fail
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Lemma 11, p. 9

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree

set_option autoImplicit false

namespace ColourApproxDecode

/-- **Lemma 11** (arXiv:2606.18035v1, p. 9). For every error `x`, if the offset of the rhombus-tree
is chosen uniformly at random in `[-L] × [-L]` (`L = 2^ℓ`), the expected cost of fixing `x` is at
most `22 log L / (3M)`. -/
theorem lemma_11 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (M : ℕ) (hM : IsPow2 M) (x : Tri) :
    (∑ o ∈ offsets ℓ, fixCost ℓ o M x) / ((2 : ℝ) ^ ℓ) ^ 2 ≤
      22 * Real.logb 2 (2 ^ ℓ) / (3 * M) := by sorry

end ColourApproxDecode
