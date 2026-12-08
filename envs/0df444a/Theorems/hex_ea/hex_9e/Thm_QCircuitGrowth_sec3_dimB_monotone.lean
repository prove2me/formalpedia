-- Prove2me | Theorems.hex_ea.hex_9e.Thm_QCircuitGrowth_sec3_dimB_monotone
-- name    : QCircuitGrowth.sec3_dimB_monotone
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:02.096733+00:00
-- url     : https://prove2.me/theorems/ea9e055a-b34f-5efe-8d63-de1582fd58cc
-- title:
--   Section III — $d^B(k)$ is non-decreasing in $k$
-- statement:
--   For every $n$ and every architecture $B$, the function $k\mapsto d^B(k)$ is non-decreasing:
--
--   $$d^B(k)\le d^B(k+1)\qquad(k\ge0).$$
--
--   This is the first of the facts on which the second proof rests.
--
--   Differences from the source:
--   - encoding: semialgebraic dimension of a set A ⊆ SU(2^n) → Krull dimension of ℝ[X]/I(A), I(A) the real polynomials in the real and imaginary parts of the entries vanishing on A, valued in WithBot ℕ∞; reason: this is the dimension of a semialgebraic set (Bochnak–Coste–Roy, Def. 2.8.1) and equals the dimension of its Zariski closure, as the paper notes citing [5]; same values
--   - generalization: n-qubit gates built from two-qubit gates, so n ≥ 2 (standing assumption, p. 1) → every n ∈ ℕ; reason: for n ≤ 1 there are no two-qubit gates, every architecture has no slots and U^B(k) = U(0) = {𝟙}; the statement holds there as well and specializes to the source for n ≥ 2
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Section III, p. 1

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension

namespace QCircuitGrowth

/-- Section III (arXiv:2205.05668v1, p. 1): `d^B(k)` is non-decreasing in `k`. -/
theorem sec3_dimB_monotone {n : ℕ} (B : Architecture n) : Monotone (dimB B) := by sorry

end QCircuitGrowth
