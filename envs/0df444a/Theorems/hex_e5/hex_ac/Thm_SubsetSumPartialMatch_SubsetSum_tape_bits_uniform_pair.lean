-- Prove2me | Theorems.hex_e5.hex_ac.Thm_SubsetSumPartialMatch_SubsetSum_tape_bits_uniform_pair
-- name    : SubsetSumPartialMatch.SubsetSum.tape_bits_uniform_pair
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:58:25.929883+00:00
-- url     : https://prove2.me/theorems/e5acedbb-45b5-41f5-9d7f-e28bc7654f00
-- title:
--   $2u$ fair bits give a uniform hash $(\alpha,\beta)\in\mathbb Z_{2^u}^2$
-- statement:
--   Read a bit string $b\in\{0,1\}^{2u}$ as the pair $\alpha=\sum_{i<u}b_i2^i$ and $\beta=\sum_{i<u}b_{u+i}2^i$. The map $b\mapsto(\alpha,\beta)$ is a bijection from $\{0,1\}^{2u}$ onto $\{0,\dots,2^u-1\}^2$. Consequently, for every event $E$ on pairs,
--   $$\frac{\#\{b\in\{0,1\}^{2u}: E(\alpha(b),\beta(b))\}}{2^{2u}}=\Pr_{\alpha,\beta}[E(\alpha,\beta)],$$
--   where on the right $\alpha,\beta$ are independent and uniform in $\mathbb Z_{2^u}$.
--
--   This justifies drawing the hash $h_{\alpha,\beta}$ uniformly from $H_p$ with $p=2^u$ (Section 2.2) from $2u$ fair coins.
--
--   **Formalization Note** The right-hand side is `hashProb (2^u) E`; the decodings are `decodeAlpha` and `decodeBeta` of the definition `TapeBits`.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, proof of Theorem 2.2, p. 14 (Putting things together: h drawn uniformly from H_p as on p. 11; n² independent attempts per layer, failure probability (1-1/(2n))^{n²}, exponentially small).

import Mathlib
import Definitions.hex_97.hex_9b.Def_SubsetSumPartialMatch_SubsetSum_Hash
import Definitions.hex_02.hex_2a.Def_SubsetSumPartialMatch_SubsetSum_TapeBits

namespace SubsetSumPartialMatch.SubsetSum

open Classical in

/-- Reading a uniformly random block of `2u` bits as `(α, β)` (first `u` bits give `α`, last `u`
bits give `β`, least significant bit first) yields `α, β` independent and uniform in
`{0, …, 2^u - 1}`: for every event `E`, the fraction of blocks with `E α β` equals
`hashProb (2^u) E`. -/
theorem tape_bits_uniform_pair (u : ℕ) (E : ℕ → ℕ → Prop) :
    ((Finset.univ.filter fun b : Fin (2 * u) → Bool => E (decodeAlpha b) (decodeBeta b)).card : ℝ) /
        2 ^ (2 * u) = hashProb (2 ^ u) E := by sorry

end SubsetSumPartialMatch.SubsetSum
