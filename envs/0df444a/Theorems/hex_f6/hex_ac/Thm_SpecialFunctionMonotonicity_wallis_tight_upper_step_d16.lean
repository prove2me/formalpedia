-- Prove2me | Theorems.hex_f6.hex_ac.Thm_SpecialFunctionMonotonicity_wallis_tight_upper_step_d16
-- name    : SpecialFunctionMonotonicity.wallis_tight_upper_step_d16
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:57:24.267429+00:00
-- url     : https://prove2.me/theorems/f6ac2868-fdb2-5e8c-b05e-e616c267f974
-- title:
--   Wallis tight upper step d16: Theorem 5.1(a2): Exact cleared-denominator step identity for f_{16}(n) = n + 1/4 + 1/(32n+16)
-- statement:
--   Theorem 5.1(a2): Exact cleared-denominator step identity for f_{16}(n) = n + 1/4 + 1/(32n+16)
--       = (32n^2 + 24n + 5)/(16*(2n+1)): step numerator equals +(6n + 1) > 0 for ALL n : Nat,
--       certifying strict increase of f_{16}(n)*w_n -> 1/pi.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.wallis_tight_upper_step_d16` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L536-L543

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.wallis_tight_upper_step_d16 (n : Nat) :
    (32 * (n + 1) ^ 2 + 24 * (n + 1) + 5) * (2 * n + 1) * (2 * n + 1) ^ 2
      = (32 * n ^ 2 + 24 * n + 5) * (2 * n + 3) * (2 * n + 2) ^ 2 + (6 * n + 1) ∧
    0 < 6 * n + 1 := by sorry
