-- Prove2me | Theorems.hex_fe.hex_f9.Thm_SpecialFunctionMonotonicity_gautschi_taylor_linear_vanish_iff
-- name    : SpecialFunctionMonotonicity.gautschi_taylor_linear_vanish_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:56:05.765976+00:00
-- url     : https://prove2.me/theorems/fef94a6e-da34-548a-9fc9-0d7407266fa0
-- title:
--   Gautschi taylor linear vanish iff: Theorem 2.1(a2): Exact linear Taylor threshold characterization for K_{s, alpha}(t):
-- statement:
--   Theorem 2.1(a2): Exact linear Taylor threshold characterization for K_{s, alpha}(t):
--       for s = p/d in (0, 1) and alpha = a/d, the cleared t^1 coefficient
--       (d - p) * (p - 2*a) is nonnegative iff 2*a <= p (i.e. alpha <= s/2) and vanishes iff 2*a = p.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.gautschi_taylor_linear_vanish_iff` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L67-L97

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.gautschi_taylor_linear_vanish_iff (p d a : Int) (hp : 0 < p) (hpd : p < d) :
    (0 ≤ (d - p) * (p - 2 * a) ↔ 2 * a ≤ p) ∧
    ((d - p) * (p - 2 * a) = 0 ↔ 2 * a = p) ∧
    (0 < (d - p) * p) := by sorry
