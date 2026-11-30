-- Prove2me | Theorems.hex_fa.hex_4f.Thm_CaiZhuInfo_Matrix_mixture_protocol_upper
-- name    : CaiZhuInfo.Matrix.mixture_protocol_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:03:45.878595+00:00
-- url     : https://prove2.me/theorems/fa4f889f-da30-479b-a7ee-e0e4e0bfbf98
-- title:
--   Mixture protocol upper bound for matrix multiplication
-- statement:
--   Let $F$ be a finite field with $q=|F|$, let $m,t,s\ge1$, and let $0\le\varepsilon\le1$. Under the product-uniform prior $U$ on $F^{t\times m}\times F^{s\times m}$ there is a (Bob-output) protocol for matrix multiplication $\mathrm{MM}(X,Y)=XY^\top$ with pointwise error at most $\varepsilon$ on every input pair and information cost
--   $$\mathrm{IC}_U(\Pi)\le\alpha_{q,t,s}(\varepsilon)\,mt\log_2q,\qquad \alpha_{q,t,s}(\varepsilon)=\Big(1-\frac{q^{ts}}{q^{ts}-1}\varepsilon\Big)^+ .$$
--
--   The protocol is the mixture protocol: with public probability $\alpha_{q,t,s}(\varepsilon)$ Alice sends $X$ and Bob outputs $XY^\top$; otherwise nothing informative is sent and Bob outputs an independent uniform matrix in $F^{t\times s}$. Its pointwise error is $(1-\alpha)(1-q^{-ts})\le\varepsilon$, and only the exact branch reveals information, namely $H(X)=mt\log_2q$ bits.
-- source:
--   Cai–Zhu, Information Complexity of Inner Product and Matrix Multiplication via Shannon-to-Min-Entropy Conversion, STOC 2027 submission #616, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/616.pdf, proof of Theorem 1.2, upper bound, p.23 (§6.3)

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct
import Definitions.hex_30.hex_8e.Def_CaiZhuInfo_Matrix_protocolKernel

open MeasureTheory
open scoped Classical ENNReal

namespace CaiZhuInfo.Matrix

theorem mixture_protocol_upper {F : Type} [Field F] [Fintype F]
    (m t s : ℕ) (hm : 0 < m) (ht : 0 < t) (hs : 0 < s) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ∃ P : Protocol (Mat F t m) (Mat F s m) (Mat F t s),
      (∀ x y, P.pointwiseError matrixProduct x y ≤ ε) ∧
      P.informationCost (matrixPrior F t s m) ≤
        alpha F t s ε * (m : ℝ) * t * logTwo (Fintype.card F) := by sorry

end CaiZhuInfo.Matrix
