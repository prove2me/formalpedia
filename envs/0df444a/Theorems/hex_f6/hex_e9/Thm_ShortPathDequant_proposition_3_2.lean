-- Prove2me | Theorems.hex_f6.hex_e9.Thm_ShortPathDequant_proposition_3_2
-- name    : ShortPathDequant.proposition_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:50.007479+00:00
-- url     : https://prove2.me/theorems/f6e92a47-6330-5454-bbfd-aee8957d8adf
-- title:
--   One-sided lower-tail bound for the correlated copy
-- statement:
--   In the setting of Proposition 3.1 ($k\ge1$, $H\not\equiv0$, optimum $x^*$, flip probability $q\in[0,1]$, $\rho=1-2q$, $X=x^*\odot t$), and for $\eta\in(0,1)$,
--   $$\Pr\bigl[H(X)\le(1-\eta)H_{\min}\bigr]\ \ge\ 1-\frac{1-\rho^k}{\eta}.$$
--
--   With $q=q_{\eta,n}$ this probability is at least $1/n$. That is how the successful set $S^{\mathrm{ns}}_\eta$ is shown to be large.
--
--   Differences from the source:
--   - encoding: probability and expectation under the product distribution with Pr[t_i = −1] = q → finite sums weighted by flipWeight q t = q^{wt t}(1−q)^{n−wt t}; reason: the point masses of that distribution on the finite cube; same values
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Proposition 3.2, p. 13 (PDF 15)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Proposition 3.2** (One-sided lower-tail bound), arXiv:2604.12131v1, p. 13 (PDF 15).

In the setting of Proposition 3.1 (`k ≥ 1`, `H ≢ 0`, optimum `x*`, flip probability `q ∈ [0, 1]`,
`ρ = 1 − 2q`, `X = x* ⊙ t`) and for `η ∈ (0, 1)`:
`Pr[H(X) ≤ (1 − η) H_min] ≥ 1 − (1 − ρ^k)/η`. -/
theorem proposition_3_2 {n k : ℕ} (hk : 1 ≤ k) (P : HomogPoly n k) (hP : ∃ x, P.eval x ≠ 0)
    (xstar : Cube n) (hxstar : P.eval xstar = Hmin P.eval) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    1 - (1 - (1 - 2 * q) ^ k) / η
      ≤ flipProb q (univ.filter fun t => P.eval (odot xstar t) ≤ (1 - η) * Hmin P.eval) := by sorry

end ShortPathDequant
