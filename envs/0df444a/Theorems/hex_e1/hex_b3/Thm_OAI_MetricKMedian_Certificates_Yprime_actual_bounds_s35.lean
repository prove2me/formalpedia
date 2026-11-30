-- Prove2me | Theorems.hex_e1.hex_b3.Thm_OAI_MetricKMedian_Certificates_Yprime_actual_bounds_s35
-- name    : OAI.MetricKMedian.Certificates.Yprime_actual_bounds_s35
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-27T10:33:01.08275+00:00
-- url     : https://prove2.me/theorems/e1b32346-61fe-4e2c-907c-2c96898d59f5
-- title:
--   OAI.MetricKMedian.Certificates.Yprime_actual_bounds_s35: intermediate lemma from OpenAI, The approximation threshold for metric k-median (result family 125)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MetricKMedian.main_finite_work`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The approximation threshold for metric k-median (result family 125)*, OpenAI Math Release, September 24, 2026, result family 125, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0), ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MetricKMedian.Certificates`, with `open Analytic`):
--
--   ```lean
--   theorem Yprime_actual_bounds_s35 {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1)
--       (hside : 1-x ≤ 1/2) :
--       h (1-x) ≤ ScalarTransfer.Yprime (P x) (k (1-x)) x+(13/25)*k (1-x) ∧
--         1/4 ≤ ScalarTransfer.Yprime (P x) (k (1-x)) x
--   ```
--
--   **Definitions.** The statement is written with `OAI.MetricKMedian.Analytic.P` (definitions bundle `OAIQ035K000` of this split); `OAI.MetricKMedian.Certificates.h` and `OAI.MetricKMedian.Certificates.k` (definitions bundle `OAIQ035K002` of this split); `OAI.MetricKMedian.ScalarTransfer.Yprime` (definitions bundle `OAIQ035K011` of this split).
--
--   **Used by.** The proof of `OAI.MetricKMedian.FiniteComparison.actual_scalar_bounds_s35` of this split imports it.
-- source:
--   OpenAI, The approximation threshold for metric k-median (result family 125), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 125; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Approximation-Threshold-for-Metric-k-Median-September-24-2026/main.pdf; Apache License 2.0)

import Mathlib
import Definitions.hex_b1.hex_bb.Def_OAIQ035K000
import Definitions.hex_a7.hex_50.Def_OAIQ035K002
import Definitions.hex_b5.hex_6c.Def_OAIQ035K011

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
namespace MetricKMedian.Certificates

open Analytic

theorem Yprime_actual_bounds_s35 {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1)
    (hside : 1-x ≤ 1/2) :
    h (1-x) ≤ ScalarTransfer.Yprime (P x) (k (1-x)) x+(13/25)*k (1-x) ∧
      1/4 ≤ ScalarTransfer.Yprime (P x) (k (1-x)) x := by
  sorry

end MetricKMedian.Certificates

end
end

end OAI
end
