-- Prove2me | Theorems.hex_ea.hex_52.Thm_CCProphetSec_lemma_4_2
-- name    : CCProphetSec.lemma_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:27:24.778387+00:00
-- url     : https://prove2.me/theorems/ea52508e-12a3-50d9-b822-f592500722d5
-- title:
--   Lemma 4.2 — time-based threshold algorithms need Ω(ln(1/ε)/ln ln(1/ε)) copies
-- statement:
--   There are $c,\varepsilon_0>0$ such that for every $\varepsilon\in(0,\varepsilon_0]$ and every $k\ge1$ with $k<c\,\ln(1/\varepsilon)/\ln\ln(1/\varepsilon)$, there is an instance on which no time-based threshold algorithm on $k$ copies achieves $\mathbb E[\mathrm{ALG}]\ge(1-\varepsilon)\mathbb E[\mathrm{OPT}]$.
--
--   Differences from the source:
--   - encoding: Ω(·) of the competition complexity as ε → 0 → explicit c, ε₀ > 0 such that for every ε ∈ (0, ε₀] every k ≥ 1 below c·ln(1/ε)/ln ln(1/ε) fails (¬ Achieves); reason: the smallest working k is then ≥ c·f(ε); if no k works the bound holds as for an infinite complexity
--   - generalization: time-based threshold algorithms ALG_τ: accept the first V > τ(t) → IsTimeThreshold: also allows randomized tie-breaking at V = τ(t) (accept iff the mark exceeds u(t)); reason: a larger class makes the lower bound stronger; u ≡ 1 gives the paper's ALG_τ, and the class is the one used for the positive results (p. 8)
--   - encoding: τ (and the tie level u): arbitrary functions → τ (and the tie level u) measurable; reason: needed for the expectation to be that of a random variable; every function the paper uses is measurable
--   - encoding: instances F ∈ Δ* = ⋃_n Δ^n, rewards V_{i,j}, i ∈ [n], j ∈ [k] → every n : ℕ and F : Fin n → Measure ℝ≥0 with each F i a probability measure; rewards indexed by Fin n × Fin k (0-based); reason: same instances; n = 0 has E[OPT] = 0 and holds for every nonempty class
--   - encoding: E[ALG], E[OPT] → lower Lebesgue integrals in [0, ∞] (ℝ≥0∞), factor ENNReal.ofReal (1 − ε); reason: values are non-negative; Δ has no finite-mean condition, so infinite expectations are allowed
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Lemma 4.2, p. 12

import Mathlib
import Definitions.hex_63.hex_08.Def_CCProphetSec_Achieves
import Definitions.hex_9c.hex_29.Def_CCProphetSec_IsTimeThreshold

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Lemma 4.2** (Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Lemma 4.2, p. 12, PDF 12).

"The `(1 − ε)`-competition complexity of the class of time-based threshold algorithms is
`Ω(ln(1/ε) / ln ln(1/ε))`."

**Formalization Note.**
* `Ω` is as `ε → 0⁺` and about the smallest `k` that works: there are `c > 0` and `ε₀ > 0` such
  that for every `ε ∈ (0, ε₀]`, no number of copies `k ≥ 1` with `k < c · ln(1/ε)/ln ln(1/ε)`
  lets a time-based threshold algorithm reach `(1 − ε)·E[OPT]` on every instance. (If no `k` works
  at all the statement still holds, as `Ω` of an infinite complexity should.)
* The class allows randomized tie-breaking (`IsTimeThreshold`), which only enlarges it, so the
  bound covers the paper's deterministic `ALG_τ`. -/
theorem lemma_4_2 :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ k : ℕ, 0 < k →
      (k : ℝ) < c * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) →
        ¬ Achieves IsTimeThreshold ε k := by sorry

end CCProphetSec
