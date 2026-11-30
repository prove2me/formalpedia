-- Prove2me | Theorems.hex_f5.hex_1c.Thm_RecoveryStorage3SUM_Tradeoff_parameter_choice_optimal
-- name    : RecoveryStorage3SUM.Tradeoff.parameter_choice_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:28:36.391529+00:00
-- url     : https://prove2.me/theorems/f51c0b65-c279-5e4d-ae5d-e2d50240fea2
-- title:
--   Section 5.1, optimality: query exponent $\le Q$ forces space exponent $\ge 7/2-Q$
-- statement:
--   Optimality of the parameter choice $\delta=\tfrac12-\varepsilon$, $t=2\varepsilon$ in Section 5.1 (p.14).
--
--   With heavy-threshold exponent $\delta$ and inversion-time exponent $t$, Section 5.1 shows that the data structure has query time $\tilde O(n^{2-\delta}+n^{1+\delta+t})$ and space $\tilde O(n+n^{2-t/2})$. So its query exponent is $\max(2-\delta,\,1+\delta+t)$ and its space exponent is $2-t/2$.
--
--   For every real $Q$:
--
--   1. if $2-\delta\le Q$ and $1+\delta+t\le Q$, then
--   $$2-\frac t2\ \ge\ \frac72-Q;$$
--   2. the choice $\delta=2-Q$, $t=2Q-3$ satisfies both constraints, and its space exponent is exactly $\tfrac72-Q$.
--
--   Taking $Q=\tfrac32+\varepsilon$ recovers the paper's choice $\delta=\tfrac12-\varepsilon$, $t=2\varepsilon$ with space exponent $2-\varepsilon$. It is the best space exponent this analysis can give at query time $\tilde O(n^{3/2+\varepsilon})$. Further improvement must come from a better inverter, such as the ideal tradeoff $S\cdot T=\tilde O(N)$ discussed in Section 1, rather than from re-tuning $(\delta,t)$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.1 (total space O~(n + n^{2-t/2}), total time O~(n^{2-delta} + n^{1+delta+t}); 'Set delta = 1/2 - eps and t = 2 eps'), p.14; optimality of this choice

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Optimality of the parameter choice of Section 5.1, p.14. The algorithm with parameters
`(δ, t)` has query-time exponent `max(2 - δ, 1 + δ + t)` and space exponent `2 - t/2`. For any
target query exponent `Q`, every `(δ, t)` meeting it (`2 - δ ≤ Q`, `1 + δ + t ≤ Q`) has space
exponent at least `7/2 - Q`, and `δ = 2 - Q`, `t = 2Q - 3` attains it. With `Q = 3/2 + ε` this
is the paper's choice `δ = 1/2 - ε`, `t = 2ε` and space exponent `2 - ε`. -/
theorem parameter_choice_optimal (Q : ℝ) :
    (∀ δ t : ℝ, 2 - δ ≤ Q → 1 + δ + t ≤ Q → 7 / 2 - Q ≤ 2 - t / 2) ∧
      (2 - (2 - Q) ≤ Q ∧ 1 + (2 - Q) + (2 * Q - 3) ≤ Q ∧ 2 - (2 * Q - 3) / 2 = 7 / 2 - Q) := by sorry

end RecoveryStorage3SUM.Tradeoff
