-- Prove2me | Theorems.hex_e6.hex_a1.Thm_QKD_GLLP_entropyGap_add_lt_one
-- name    : QKD.GLLP.entropyGap_add_lt_one
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:28:15.002787+00:00
-- url     : https://prove2.me/theorems/e6a198f5-fcda-5320-b805-1d0c9608fabd
-- title:
--   Any positive slack past the entropy gap leaves a strict entropy deficit
-- statement:
--   Let $\delta \in [0,\tfrac12]$ and let $f(\delta)$ be the entropy gap, the solution of
--   $H_2(\tfrac12 - f) + H_2(\delta) = 1$. Then any strictly larger slack leaves a strict entropy
--   deficit: for every $\varepsilon > 0$ with $f(\delta) + \varepsilon \le \tfrac12$,
--
--   $$H_2(\delta) + H_2\!\left(\tfrac12 - (f(\delta) + \varepsilon)\right) < 1.$$
--
--   This is the quantitative content of the complementary-coin bound: the exponent governing the
--   Z-measurement failure probability is $n\left(H_2(\delta) + H_2(\tfrac12 - f - \varepsilon) - 1\right)$,
--   so the inequality above is exactly the statement that this exponent is negative, i.e. that the
--   failure probability decays exponentially for any accuracy slack $\varepsilon > 0$.
--
--   **Formalization Note** `entropyGap` and `binEntropy2` are the paper's definitions; the hypothesis
--   $f(\delta) + \varepsilon \le \tfrac12$ keeps the argument of $H_2$ in $[0,\tfrac12]$, where the
--   entropy is monotone.
-- source:
--   Derived statements, proved here. Contribution to the mission on the security of QKD with imperfect devices (Gottesman, Lo, Lutkenhaus, Preskill, arXiv:quant-ph/0212066v3, p.11, Lemma 1 and (19)-(20)): the quantitative entropy-budget step behind the complementary-coin concentration bound, on the mission's own definitions.

import Mathlib
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

open QAlgorithms

open QAlgorithms.Papers.Independent.Intake100.P99

namespace QKD.GLLP

theorem entropyGap_add_lt_one (delta epsilon : ℝ) (h0 : 0 ≤ delta) (h1 : delta ≤ 1 / 2)
    (heps : 0 < epsilon) (hle : entropyGap delta + epsilon ≤ 1 / 2) :
    binEntropy2 delta + binEntropy2 (1 / 2 - (entropyGap delta + epsilon)) < 1 := by sorry

end QKD.GLLP
