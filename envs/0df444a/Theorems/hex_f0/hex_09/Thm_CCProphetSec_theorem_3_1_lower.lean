-- Prove2me | Theorems.hex_f0.hex_09.Thm_CCProphetSec_theorem_3_1_lower
-- name    : CCProphetSec.theorem_3_1_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:42:10.563774+00:00
-- url     : https://prove2.me/theorems/f009bf86-5377-5b88-a4eb-8413ccf6fe25
-- title:
--   Theorem 3.1 (lower bound): single-threshold algorithms need $\Omega(\ln(1/\varepsilon))$ copies
-- statement:
--   This is the lower half of Theorem 3.1: single-threshold algorithms need $\Omega(\ln(1/\varepsilon))$ copies.
--
--   There are constants $c>0$ and $\varepsilon_0>0$ such that for every $\varepsilon\in(0,\varepsilon_0]$ and every number of copies $k\ge1$ with
--   $$k<c\,\ln(1/\varepsilon),$$
--   there is an instance $F_1,\dots,F_n$ on which every single-threshold algorithm on $k$ copies of each reward earns $\mathbb E[\mathrm{ALG}]<(1-\varepsilon)\,\mathbb E[\mathrm{OPT}]$. A single-threshold algorithm selects the first reward whose value exceeds a fixed threshold $\tau$, ties $V=\tau$ being broken by the reward's uniform mark against a fixed level $u$.
--
--   The paper derives this half from the i.i.d. lower bound of Brustle et al. (arXiv:2402.11084); together with the blind single-threshold upper bound it gives $\Theta(\ln(1/\varepsilon))$.
--
--   **Formalization Note.** `Achieves IsSingleThreshold ε k` says that on every instance some single-threshold rule (`timeRule` with constant threshold and tie level) on `k` copies reaches `(1 − ε)·E[OPT]`; the statement asserts that this fails for every `k ≥ 1` below `c · ln(1/ε)`.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, https://arxiv.org/abs/2411.10892, Theorem 3.1 (lower bound part), p. 9 (citing Brustle et al., arXiv:2402.11084)

import Mathlib
import Definitions.hex_63.hex_08.Def_CCProphetSec_Achieves
import Definitions.hex_1d.hex_77.Def_CCProphetSec_IsSingleThreshold

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Theorem 3.1, lower bound** (Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Theorem 3.1, p. 9, PDF 9): single-threshold algorithms need `Ω(ln(1/ε))` copies. -/
theorem theorem_3_1_lower :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ k : ℕ, 0 < k →
      (k : ℝ) < c * Real.log (1 / ε) → ¬ Achieves IsSingleThreshold ε k := by sorry

end CCProphetSec
