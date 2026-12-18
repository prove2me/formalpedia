-- Prove2me | Theorems.hex_fc.hex_2c.Thm_QCircuitGrowth_eq_11
-- name    : QCircuitGrowth.eq_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:47.665928+00:00
-- url     : https://prove2.me/theorems/fc2cd890-9f44-5996-a611-dcd4a3faee5f
-- title:
--   Eq. (11) — critical points of $F_k$ are null, and $F_k^{-1}(U(s))$ is null when $d(s)<d^B(k)$
-- statement:
--   Fix $n$, an architecture $B$ and $k\ge0$, and decompose $SU(4)^{k|B|}=R\cup R^c$, where $R$ is the set of regular points where $dF_k$ has maximal rank and $R^c$ the set of critical points. Then:
--
--   1. $R^c$ has Haar measure zero;
--   2. for every $s$ with $d(s)<d^B(k)$, the set $F_k^{-1}(U(s))\cap R$ has Haar measure zero;
--   3. hence, for every $s$ with $d(s)<d^B(k)$, the preimage $F_k^{-1}(U(s))$ has Haar measure zero.
--
--   With $s=\lfloor ck\rfloor$ and Eq. (10) this shows that almost all gates at step $k$ have complexity greater than $\lfloor ck\rfloor$.
--
--   Differences from the source:
--   - generalization: the decomposition (11) and the null-set claims for s = ⌊ck⌋ → parts 2 and 3 for every s with d(s) < d^B(k); part 1 for every n, B, k; reason: the paper's argument uses only d(⌊ck⌋) < d^B(k) (Eq. (10)); the statement specializes to s = ⌊ck⌋ under the hypotheses of Eq. (10)
--   - reading: 'R is the set of regular points where F has maximal rank' → rank of the real derivative of the polynomial extension of F_k restricted to the tangent space of SU(4)^{k|B|}; maximal = supremum over SU(4)^{k|B|}; reason: the rank of F_k as a smooth map of real manifolds
--   - reading: 'zero measure' / 'almost all x' on SU(4)^m (measure not named) → the Haar probability measure on SU(4)^m: product of m normalized Haar measures on SU(4); reason: the random circuits draw each two-qubit gate from SU(4); Haar measure is the standard law, and the null sets are the same for every measure with a smooth positive density
--   - encoding: semialgebraic dimension of a set A ⊆ SU(2^n) → Krull dimension of ℝ[X]/I(A), I(A) the real polynomials in the real and imaginary parts of the entries vanishing on A, valued in WithBot ℕ∞; reason: this is the dimension of a semialgebraic set (Bochnak–Coste–Roy, Def. 2.8.1) and equals the dimension of its Zariski closure, as the paper notes citing [5]; same values
--   - generalization: n-qubit gates built from two-qubit gates, so n ≥ 2 (standing assumption, p. 1) → every n ∈ ℕ; reason: for n ≤ 1 there are no two-qubit gates, every architecture has no slots and U^B(k) = U(0) = {𝟙}; the statement holds there as well and specializes to the source for n ≥ 2
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Eq. (11), p. 2

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension
import Definitions.hex_d0.hex_b7.Def_QCircuitGrowth_Rank

open MeasureTheory

namespace QCircuitGrowth

/-- Eq. (11) (arXiv:2205.05668v1, p. 2). Decompose `SU(4)^{k|B|} = R ∪ Rᶜ` into the regular points
of `F_k` (maximal rank of `dF_k`) and the critical points. Then (a) `Rᶜ` has Haar measure zero;
(b) `F_k⁻¹(U(s)) ∩ R` has Haar measure zero whenever `d(s) < d^B(k)`; (c) hence `F_k⁻¹(U(s))` has
Haar measure zero whenever `d(s) < d^B(k)`. -/
theorem eq_11 {n : ℕ} (B : Architecture n) (k : ℕ) :
    haarProd (k * B.size) (criticalSet B k) = 0 ∧
    (∀ s : ℕ, dimU n s < dimB B k →
      haarProd (k * B.size) (F B k ⁻¹' U n s ∩ regularSet B k) = 0) ∧
    (∀ s : ℕ, dimU n s < dimB B k → haarProd (k * B.size) (F B k ⁻¹' U n s) = 0) := by sorry

end QCircuitGrowth
