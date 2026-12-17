-- Prove2me | Theorems.hex_fa.hex_91.Thm_ShortPathDequant_lemma_5_6
-- name    : ShortPathDequant.lemma_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:30.326645+00:00
-- url     : https://prove2.me/theorems/fa918536-50a8-58dc-9d53-5f84d1323f03
-- title:
--   Rounded binomial lower bound $\binom N{\lfloor Nt\rfloor}\ge2^{Nh(t)}/(eN(N+1))$
-- statement:
--   Let $N\ge1$ be an integer, $t\in[0,1/2]$ and $r=\lfloor Nt\rfloor$. Then
--   $$\binom Nr\ \ge\ \frac1{eN(N+1)}\,2^{Nh(t)}.$$
--
--   This is Lemma 5.5 with the layer index rounded down from $Nt$. It is used with $N=\lfloor n/2\rfloor$ light coordinates in Theorem 3.5.
--
--   Differences from the source: none.
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Lemma 5.6, p. 26 (PDF 28)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Lemma 5.6** (Rounded binomial lower bound), arXiv:2604.12131v1, p. 26 (PDF 28):
for an integer `N ≥ 1`, `t ∈ [0, 1/2]` and `r = ⌊N t⌋`, `C(N, r) ≥ 2^{N h(t)} / (e N (N + 1))`. -/
theorem lemma_5_6 (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (2 : ℝ) ^ (N * h t) / (Real.exp 1 * N * (N + 1)) ≤ (N.choose ⌊N * t⌋₊ : ℝ) := by sorry

end ShortPathDequant
