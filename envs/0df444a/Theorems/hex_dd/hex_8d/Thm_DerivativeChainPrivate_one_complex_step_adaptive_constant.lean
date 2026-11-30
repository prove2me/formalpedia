-- Prove2me | Theorems.hex_dd.hex_8d.Thm_DerivativeChainPrivate_one_complex_step_adaptive_constant
-- name    : DerivativeChainPrivate.one_complex_step_adaptive_constant
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-29T04:10:33.644693+00:00
-- url     : https://prove2.me/theorems/dd8d90ac-6a5b-5e3f-8524-b818e414041e
-- title:
--   Adaptive Half-Block Constant $(2 + \sqrt{2})(\sqrt{13} - \sqrt{6}) < 4$ for One Complex Source Step
-- statement:
--   Let $\sigma_h, \sigma_1, \sigma_n \ge 0$ satisfy $\sigma_1 \le \sigma_n$ and the half-block variance contraction $\sigma_h^2 \le \frac{1}{2}\sigma_n^2$. Then
--
--   $$
--   \sqrt{\sigma_n^2 - \sigma_1^2} + 2\sqrt{3}\,(\sigma_1 - \sigma_h) \;\le\; (2 + \sqrt{2})(\sqrt{13} - \sqrt{6})\,(\sigma_n - \sigma_h),
--   $$
--
--   and the constant satisfies $(2 + \sqrt{2})(\sqrt{13} - \sqrt{6}) \approx 3.94704 < 4$.
--
--   Combined with the Schur-martingale one-step bound $W_n \le \sqrt{\sigma_n^2 - \sigma_{n-1}^2}$ and the collinear lower-block bound $B_{h, n-1} \le 2\sqrt{3}(\sigma_{n-1} - \sigma_h)$, this proves the adaptive half-block inequality $B_{h,n} < 4(\sigma_n - \sigma_h)$ for every complex polynomial whose first derivative $p'$ has collinear roots.
-- source:
--   Derivative-Chain Research Continuation (2026-11-25), branch origin/codex/q2-unrestricted-push-20261125, transport-bridges-20261125/RESULT.md Section 5 eq. (F).

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem DerivativeChainPrivate.one_complex_step_adaptive_constant
    (σh σ1 σn : ℝ)
    (hσh : 0 ≤ σh) (hσ1 : 0 ≤ σ1) (hσn : 0 ≤ σn)
    (h1n : σ1 ≤ σn)
    (hcontr : σh ^ 2 ≤ σn ^ 2 / 2) :
    Real.sqrt (σn ^ 2 - σ1 ^ 2) + 2 * Real.sqrt 3 * (σ1 - σh) ≤
      (2 + Real.sqrt 2) * (Real.sqrt 13 - Real.sqrt 6) * (σn - σh) ∧
    (2 + Real.sqrt 2) * (Real.sqrt 13 - Real.sqrt 6) < 4 := by sorry
