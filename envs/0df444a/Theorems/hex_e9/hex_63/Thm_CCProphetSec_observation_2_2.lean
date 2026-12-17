-- Prove2me | Theorems.hex_e9.hex_63.Thm_CCProphetSec_observation_2_2
-- name    : CCProphetSec.observation_2_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:29.228607+00:00
-- url     : https://prove2.me/theorems/e963cbe3-55f2-514a-8b11-de2d3ca83219
-- title:
--   Observation 2.2 — a non-increasing threshold function is at least as good on every instance
-- statement:
--   For every measurable threshold function $\tau$ there is a non-increasing threshold function $\tau'$ on $[0,1]$, chosen independently of the instance, such that for every instance
--   $$\mathbb E[\mathrm{ALG}_{\tau'}]\ \ge\ \mathbb E[\mathrm{ALG}_\tau].$$
--
--   Differences from the source:
--   - encoding: τ, τ′ : [0, 1] → ℝ≥0; ALG_τ → τ, τ′ : ℝ → ℝ≥0 measurable, τ′ antitone on [0, 1]; timeRule τ (fun _ => 1); reason: only [0, 1] matters; u ≡ 1 accepts exactly V > τ(t) almost surely
--   - encoding: every instance → every n, k and probability laws F : Fin n → Measure ℝ≥0, k copies each; reason: every finite family of independent rewards is such an input with k = 1
--   - encoding: E[ALG_τ], E[ALG_τ′] → lower Lebesgue integrals in [0, ∞] (ℝ≥0∞); reason: values are non-negative; Δ has no finite-mean condition, so infinite expectations are allowed
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Observation 2.2, p. 9

import Mathlib
import Definitions.hex_36.hex_ca.Def_CCProphetSec_value
import Definitions.hex_66.hex_b6.Def_CCProphetSec_timeRule

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Observation 2.2** (Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Observation 2.2, p. 9, PDF 9).

"For every threshold function `τ : [0, 1] → R≥0`, there exists a non-increasing threshold function
`τ′ : [0, 1] → R≥0`, for which for every instance it holds that `E[ALG_τ′] ≥ E[ALG_τ]`."

**Formalization Note.**
* `ALG_τ` is `timeRule τ (fun _ => 1)` (accept `V_e > τ(t_e)`).
* `τ′` is chosen before the instance (the paper's "sorted version of `τ`"); it is non-increasing
  on `[0, 1]` and measurable.
* "Every instance": every `n`, every `k` and every family of probability laws, with `k` copies of
  each (every finite family of independent rewards is such an input with `k = 1`, and the `k`-copy
  inputs are the instances used in the paper).
* `τ` is any measurable function (only `[0, 1]` matters). -/
theorem observation_2_2 (τ : ℝ → ℝ≥0) (hτ : Measurable τ) :
    ∃ τ' : ℝ → ℝ≥0, Measurable τ' ∧ AntitoneOn τ' (Set.Icc (0 : ℝ) 1) ∧
      ∀ (n k : ℕ) (F : Fin n → Measure ℝ≥0), (∀ i, IsProbabilityMeasure (F i)) →
        value n k F (timeRule τ (fun _ => 1)) ≤ value n k F (timeRule τ' (fun _ => 1)) := by sorry

end CCProphetSec
