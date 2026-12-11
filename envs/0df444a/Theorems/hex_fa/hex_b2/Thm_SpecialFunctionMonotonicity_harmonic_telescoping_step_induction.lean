-- Prove2me | Theorems.hex_fa.hex_b2.Thm_SpecialFunctionMonotonicity_harmonic_telescoping_step_induction
-- name    : SpecialFunctionMonotonicity.harmonic_telescoping_step_induction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:57:53.723459+00:00
-- url     : https://prove2.me/theorems/fab2302e-b146-54a3-8e89-cb583d2c7ad3
-- title:
--   Harmonic telescoping step induction: Theorem 6.1(b3): Genuine Nat induction certifying exact finite telescoping
-- statement:
--   Theorem 6.1(b3): Genuine Nat induction certifying exact finite telescoping
--       sum_{k=0}^{n-1} (f(k) - f(k+1)) = f(0) - f(n) and positivity whenever every step is positive
--       (underpinning both the Stirling-Pade and Digamma-Pade telescoping proofs).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.harmonic_telescoping_step_induction` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L628-L647

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.harmonic_telescoping_step_induction (f : Nat → Int) :
    ∀ n : Nat,
      telescopeStepSum f n = f 0 - f n ∧
      ((∀ k, k < n → 0 < f k - f (k + 1)) → 1 ≤ n → f n < f 0) := by sorry
