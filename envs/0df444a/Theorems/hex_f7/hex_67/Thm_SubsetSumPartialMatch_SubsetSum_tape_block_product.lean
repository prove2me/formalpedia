-- Prove2me | Theorems.hex_f7.hex_67.Thm_SubsetSumPartialMatch_SubsetSum_tape_block_product
-- name    : SubsetSumPartialMatch.SubsetSum.tape_block_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:58:22.981335+00:00
-- url     : https://prove2.me/theorems/f767f043-c76d-537c-a53d-8fdee30733aa
-- title:
--   Disjoint blocks of the random tape are independent and uniform
-- statement:
--   Let $\omega\in\{0,1\}^{\mathbb N}$ be a random tape of independent fair bits. Fix a block length $u$, a number of blocks $m$ and an offset $o$, and for $j<m$ let $\omega^{(j)}=(\omega_{o+ju},\dots,\omega_{o+ju+u-1})\in\{0,1\}^u$ be the $j$-th block. For any sets $S_0,\dots,S_{m-1}\subseteq\{0,1\}^u$,
--   $$\Pr_\omega\bigl[\omega^{(j)}\in S_j\ \text{for all } j<m\bigr]=\prod_{j<m}\frac{|S_j|}{2^u}.$$
--
--   That is, the blocks are independent and each is uniform on $\{0,1\}^u$. This is the form in which the subset sum algorithm's repeated attempts, each reading its own fresh coins, are analysed.
--
--   **Formalization Note** The tape law is `tapeMeasure`, the infinite product of fair coins; probabilities are in `ℝ≥0∞`.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, proof of Theorem 2.2, p. 14 (Putting things together: h drawn uniformly from H_p as on p. 11; n² independent attempts per layer, failure probability (1-1/(2n))^{n²}, exponentially small).

import Mathlib
import Definitions.hex_0d.hex_a7.Def_SubsetSumPartialMatch_SubsetSum_RAM
import Definitions.hex_02.hex_2a.Def_SubsetSumPartialMatch_SubsetSum_TapeBits

open scoped ENNReal

namespace SubsetSumPartialMatch.SubsetSum

/-- Disjoint blocks of the random tape are independent and uniform: the probability that, for
each `j < m`, the `j`-th block of `u` bits starting at `off` lies in `S_j` is
`∏_j |S_j| / 2^u`. -/
theorem tape_block_product (u m off : ℕ) (S : Fin m → Finset (Fin u → Bool)) :
    tapeMeasure {ω | ∀ j : Fin m, tapeBlock ω off u j ∈ S j} =
      ∏ j, ((S j).card : ℝ≥0∞) / 2 ^ u := by sorry

end SubsetSumPartialMatch.SubsetSum
