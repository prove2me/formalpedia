-- Prove2me | Theorems.hex_ee.hex_7d.Thm_RandRegSparse_theorem_C_1
-- name    : RandRegSparse.theorem_C_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:40:04.839488+00:00
-- url     : https://prove2.me/theorems/ee7d6c55-e9fc-5b56-8736-542934bb9134
-- title:
--   Theorem C.1 — tight two-sided bound on the matching loss of $K$-chains
-- statement:
--   Let $p\in(0,1)$, $q=1-p$, and $D\sim\mathcal D_p$. For any $K$ and $n$,
--   $$npq^K\Bigl(\frac{(1-q^K)^2}{2-q^K}-\exp\bigl(-(n-3K-2)pq^K/2\bigr)\Bigr)-1\le L(C_{n,K})\le npq^K\Bigl(\frac{(1-q^K)^2}{2-q^K}+q^K+1\Bigr)+1.$$
--
--   Differences from the source: none.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Theorem C.1, p. 50

import Mathlib
import Definitions.hex_8e.hex_c4.Def_RandRegSparse_KChain
import Definitions.hex_61.hex_7a.Def_SparseMatchingDesign_matchingLoss

namespace RandRegSparse

/-- **Theorem C.1** (Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network
Designs, arXiv:2606.14995v2, Theorem C.1, p. 50). For any `K` and `n`,
`npq^K((1 − q^K)²/(2 − q^K) − exp(−(n − 3K − 2)pq^K/2)) − 1 ≤ L(C_{n,K})
 ≤ npq^K((1 − q^K)²/(2 − q^K) + q^K + 1) + 1`.

**Formalization Note.** `L(C_{n,K})` is the published `SparseMatchingDesign.matchingLoss p ⊤
(kChain n K)` under `D_p`. `n − 3K − 2` is real. Every `n, K ∈ ℕ`. -/
theorem theorem_C_1 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (n K : ℕ) :
    n * p * (1 - p) ^ K * ((1 - (1 - p) ^ K) ^ 2 / (2 - (1 - p) ^ K) -
        Real.exp (-(((n : ℝ) - 3 * K - 2) * p * (1 - p) ^ K / 2))) - 1 ≤
        SparseMatchingDesign.matchingLoss p ⊤ (kChain n K) ∧
      SparseMatchingDesign.matchingLoss p ⊤ (kChain n K) ≤
        n * p * (1 - p) ^ K * ((1 - (1 - p) ^ K) ^ 2 / (2 - (1 - p) ^ K) + (1 - p) ^ K + 1) + 1 := by sorry

end RandRegSparse
