-- Prove2me | Theorems.hex_f8.hex_e9.Thm_CCProphetSec_lemma_4_1
-- name    : CCProphetSec.lemma_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:33:30.422065+00:00
-- url     : https://prove2.me/theorems/f8e9969f-a322-55b8-9b7c-897c05a74071
-- title:
--   Lemma 4.1 — the blind algorithm with the Section 4.1 quantile needs O(ln(1/ε)/ln ln(1/ε)) copies
-- statement:
--   Let $\alpha_k(t)=\tfrac12$ for $t\le2/k$ and $\alpha_k(t)=1/(tk)$ for $t>2/k$. There are $C,\varepsilon_0>0$ such that for every $\varepsilon\in(0,\varepsilon_0]$ the $(1-\varepsilon)$-competition complexity $k$ of the blind algorithm defined by $\alpha_k$ exists and
--   $$k\ \le\ C\,\frac{\ln(1/\varepsilon)}{\ln\ln(1/\varepsilon)}.$$
--
--   Differences from the source:
--   - encoding: O(·) of the competition complexity as ε → 0 → explicit C, ε₀ > 0 and, for every ε ∈ (0, ε₀], a k with IsCompetitionComplexity and k ≤ C·ln(1/ε)/ln ln(1/ε); reason: O as ε → 0⁺; existence is asserted, so no sInf ∅ = 0 vacuity
--   - reading: blind algorithm (threshold τ(t) = max{x | Pr[OPT ≤ x] ≤ α(t)}): 'returns the first value exceeding τ' with all distributions assumed continuous 'without loss by allowing the algorithms to use randomization to break ties' (p. 8) → ties V = τ(t) are broken by the reward's independent uniform mark: accept iff (V, U) > (τ(t), u(t)) lexicographically; u ≡ 1 is the deterministic rule; reason: the paper's positive results are proved for continuous distributions and extended to all of Δ by this device; instances keep atoms (the hardness instances are point masses)
--   - encoding: instances F ∈ Δ* = ⋃_n Δ^n, rewards V_{i,j}, i ∈ [n], j ∈ [k] → every n : ℕ and F : Fin n → Measure ℝ≥0 with each F i a probability measure; rewards indexed by Fin n × Fin k (0-based); reason: same instances; n = 0 has E[OPT] = 0 and holds for every nonempty class
--   - encoding: E[ALG], E[OPT] → lower Lebesgue integrals in [0, ∞] (ℝ≥0∞), factor ENNReal.ofReal (1 − ε); reason: values are non-negative; Δ has no finite-mean condition, so infinite expectations are allowed
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Lemma 4.1, p. 11

import Mathlib
import Definitions.hex_21.hex_a2.Def_CCProphetSec_IsCompetitionComplexity
import Definitions.hex_b7.hex_91.Def_CCProphetSec_IsBlind
import Definitions.hex_04.hex_f3.Def_CCProphetSec_alpha41

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Lemma 4.1** (Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Lemma 4.1, p. 11, PDF 11).

"The `(1 − ε)`-competition complexity of the blind algorithm defined by `α` is
`O(ln(1/ε) / ln ln(1/ε))`", where (Section 4.1) `α(t) = 1/2` if `t ≤ 2/k` and `α(t) = 1/(tk)` if
`t > 2/k`.

**Formalization Note.**
* The class is the one blind algorithm with quantile function `alpha41 k` on `k` copies (the
  quantile function depends on `k`, so the class is `fun n k F D => IsBlind (alpha41 k) n k F D`).
* `O` is as `ε → 0⁺`: there are `C > 0` and `ε₀ > 0` such that for every `ε ∈ (0, ε₀]` the
  competition complexity exists and is at most `C · ln(1/ε)/ln ln(1/ε)`. Existence is part of the
  statement, so it does not hold vacuously when no `k` works.
* Thresholds are the tie-broken ones of `blindRule` (p. 8); instances are arbitrary laws on
  `[0, ∞)`. -/
theorem lemma_4_1 :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      ∃ k : ℕ, IsCompetitionComplexity (fun n k F D => IsBlind (alpha41 k) n k F D) ε k ∧
        (k : ℝ) ≤ C * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) := by sorry

end CCProphetSec
