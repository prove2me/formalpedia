-- Prove2me | Theorems.hex_f9.hex_b6.Thm_QCircuitGrowth_sec2_first_proof
-- name    : QCircuitGrowth.sec2_first_proof
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:58.696617+00:00
-- url     : https://prove2.me/theorems/f9b69d0c-d3f6-5c74-b99c-a9218e8e9240
-- title:
--   Section II, first proof — almost all $(k+1)$-block gates are not $k$-block gates, for $k<K$
-- statement:
--   Fix $n$ and an architecture $B$, and let $K$ be the least integer such that $U^B(K)$ is Zariski dense in $SU(2^n)$. For every $k<K$, almost every $x\in SU(4)^{(k+1)|B|}$ satisfies
--
--   $$F_{k+1}(x)\notin U^B(k),$$
--
--   that is, the set $\{x : F_{k+1}(x)\in U^B(k)\}$ has Haar measure zero. In words: almost all $n$-qubit gates generated with $k+1$ blocks cannot be generated with $k$ blocks.
--
--   This is the main result of the paper's first proof.
--
--   Differences from the source:
--   - reading: 'Define K to be the minimal integer such that the Zariski closure of U^B(K) is SU(2^n)'; claim for ∀ k < K → K is a hypothesis IsLeast {k | zariskiClosure (U^B(k)) = SU(2^n)} K, and k < K; reason: IsLeast is the definition of K; when no U^B(k) is Zariski dense, K does not exist and the claim has no content
--   - reading: 'zero measure' / 'almost all x' on SU(4)^m (measure not named) → the Haar probability measure on SU(4)^m: product of m normalized Haar measures on SU(4); reason: the random circuits draw each two-qubit gate from SU(4); Haar measure is the standard law, and the null sets are the same for every measure with a smooth positive density
--   - generalization: n-qubit gates built from two-qubit gates, so n ≥ 2 (standing assumption, p. 1) → every n ∈ ℕ; reason: for n ≤ 1 there are no two-qubit gates, every architecture has no slots and U^B(k) = U(0) = {𝟙}; the statement holds there as well and specializes to the source for n ≥ 2
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Section II, p. 1

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension

open MeasureTheory

namespace QCircuitGrowth

/-- Section II, first proof (arXiv:2205.05668v1, p. 1). Let `K` be the least `k` such that the
Zariski closure of `U^B(k)` is all of `SU(2^n)`. For every `k < K`, almost every
`x ∈ SU(4)^{(k+1)|B|}` (Haar measure) has `F_{k+1}(x) ∉ U^B(k)`: almost all gates generated with
`k + 1` blocks cannot be generated with `k` blocks. -/
theorem sec2_first_proof {n : ℕ} (B : Architecture n) (K : ℕ)
    (hK : IsLeast {k | zariskiClosure (UB B k) = SUset n} K) (k : ℕ) (hk : k < K) :
    haarProd ((k + 1) * B.size) {x | F B (k + 1) x ∈ UB B k} = 0 := by sorry

end QCircuitGrowth
