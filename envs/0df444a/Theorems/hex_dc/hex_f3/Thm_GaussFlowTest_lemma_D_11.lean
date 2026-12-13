-- Prove2me | Theorems.hex_dc.hex_f3.Thm_GaussFlowTest_lemma_D_11
-- name    : GaussFlowTest.lemma_D_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:26:49.11642+00:00
-- url     : https://prove2.me/theorems/dcf35bad-c410-5c36-b372-28a6a3dc2329
-- title:
--   Lemma D.11 — $h_{q,q-3}$ is nondecreasing on $[0,1/(3q)]$ and $h_{q,q-3}(d^2)\ge qd^2[1-2/q-\frac{q-1}2d^2-\sqrt{3(q-1)/(2q)}\,d]_+^2$
-- statement:
--   For every integer $q\ge12$, the function $h_{q,q-3}$ of (D.24) is nondecreasing on $[0,1/(3q)]$, and for $0\le d^2\le1/(3q)$: $h_{q,q-3}(d^2)\ge qd^2\,[1-2/q-\frac{q-1}2d^2-\sqrt{3(q-1)/(2q)}\,d]_+^2$ (D.126).
--
--   Differences from the source: none.
-- source:
--   arXiv:2609.40270v1, Lemma D.11, p. 38

import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Lemma D.11** (local lower bound for higher-copy rejection), arXiv:2609.40270v1, p. 38.
For every integer `q ≥ 12`, `h_{q,q−3}` is nondecreasing on `[0, 1/(3q)]`, and for
`0 ≤ d² ≤ 1/(3q)`: `h_{q,q−3}(d²) ≥ q d² [1 − 2/q − ((q − 1)/2) d² − √(3(q − 1)/(2q)) d]₊²` (D.126). -/
theorem lemma_D_11 (q : ℕ) (hq : 12 ≤ q) :
    MonotoneOn (hql q ((q : ℝ) - 3)) (Set.Icc 0 (1 / (3 * q))) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (1 / (3 * q)),
        q * x * (max (1 - 2 / q - ((q : ℝ) - 1) / 2 * x -
          Real.sqrt (3 * ((q : ℝ) - 1) / (2 * q)) * Real.sqrt x) 0) ^ 2 ≤ hql q ((q : ℝ) - 3) x := by sorry

end GaussFlowTest
