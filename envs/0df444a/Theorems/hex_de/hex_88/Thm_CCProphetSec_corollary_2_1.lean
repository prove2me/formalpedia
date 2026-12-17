-- Prove2me | Theorems.hex_de.hex_88.Thm_CCProphetSec_corollary_2_1
-- name    : CCProphetSec.corollary_2_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:20:07.573264+00:00
-- url     : https://prove2.me/theorems/de887d95-9e55-50bf-95e6-80342b1a3ce7
-- title:
--   Corollary 2.1 — p_τ(t, F₁, …, Fₙ) ≤ p_τ(t, n copies of ⁿ√(F₁ · … · Fₙ))
-- statement:
--   For every measurable threshold function $\tau$, $n\ge1$, probability laws $F_1,\dots,F_n$ on $[0,\infty)$ and $t\in[0,1]$,
--   $$p_\tau(t,F_1,\dots,F_n)\ \le\ p_\tau\big(t,\underbrace{\sqrt[n]{F_1\cdots F_n},\dots,\sqrt[n]{F_1\cdots F_n}}_{n\text{ times}}\big).$$
--
--   Differences from the source:
--   - encoding: τ : [0, 1] → ℝ≥0, every threshold function; t unspecified → τ : ℝ → ℝ≥0 measurable; t ∈ [0, 1]; reason: only τ on [0, t] ⊆ [0, 1] is used; p_τ is defined for t ∈ [0, 1]
--   - encoding: ⁿ√(F₁ · … · Fₙ) as a distribution; F_1, …, F_n → its CDF x ↦ (cdfOf (maxLaw F) x)^(1/n), passed to pTau; F : Fin n → Measure ℝ≥0 with 1 ≤ n; reason: p_τ depends only on the CDF; a list F_1, …, F_n has n ≥ 1
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Corollary 2.1, p. 9

import Mathlib
import Definitions.hex_74.hex_9a.Def_CCProphetSec_pTauFam
import Definitions.hex_9f.hex_b7.Def_CCProphetSec_cdfOf
import Definitions.hex_bc.hex_f5.Def_CCProphetSec_maxLaw

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Corollary 2.1** (Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Corollary 2.1, p. 9, PDF 9).

"For every threshold function `τ : [0, 1] → R≥0`, and distributions `F_1, …, F_n`, it holds that
`p_τ(t, F_1, …, F_n) ≤ p_τ(t, ⁿ√(F_1 · … · F_n), …, ⁿ√(F_1 · … · F_n))` (`n` times)."

**Formalization Note.**
* `F_1 · … · F_n` is `maxLaw F`; `ⁿ√(F_1 · … · F_n)` is given by its CDF
  `x ↦ (cdfOf (maxLaw F) x)^(1/n)` (p. 8), which is all `p_τ` uses.
* `n ≥ 1` (a list `F_1, …, F_n`); `t ∈ [0, 1]`; `τ` any measurable function. -/
theorem corollary_2_1 (τ : ℝ → ℝ≥0) (hτ : Measurable τ) (n : ℕ) (hn : 1 ≤ n)
    (F : Fin n → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (F i)] (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pTauFam τ t (fun i => cdfOf (F i)) ≤
      pTauFam τ t (fun _ : Fin n => fun x => (cdfOf (maxLaw F) x) ^ ((1 : ℝ) / n)) := by sorry

end CCProphetSec
