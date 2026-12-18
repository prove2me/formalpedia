-- Prove2me | Theorems.hex_e3.hex_a4.Thm_ChoresWMMS_theorem_5
-- name    : ChoresWMMS.theorem_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:38.704524+00:00
-- url     : https://prove2.me/theorems/e3a4fc85-f78c-5f6f-a7d6-64c65312f16d
-- title:
--   Theorem 5 — the lower bound (n + √(5n² − 4n))/(2n) for every n ≥ 2
-- statement:
--   For every integer $n\ge2$ there is an instance with exactly $n$ agents (positive weights summing to 1 in decreasing order, nonnegative additive costs) in which no allocation is better than $\frac{n+\sqrt{5n^2-4n}}{2n}$-WMMS.
--
--   Differences from the source:
--   - encoding: 'there is an instance' of the model of p. 5 → an instance on Fin n agents and Fin m items that is Valid (positive weights, nonnegative costs), Normalized (∑ w = 1) and has decreasing weights; 'no allocation better than ρ-WMMS' is NoAllocationBetterThan I ρ (for every allocation and every β < ρ, not β-WMMS); reason: the paper's model and wording; ∀ β < ρ is equivalent to ∀ β ∈ [1, ρ) since a β-WMMS allocation with β < 1 is 1-WMMS
--   - encoding: n ≥ 2 → n ≥ 2 with the implied instance [NeZero n]; reason: the binder only supplies n ≠ 0, implied by n ≥ 2
-- source:
--   arXiv:2510.06581v2, Theorem 5, p. 17 (proof Appendix C.2, pp. 34-35)

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

/-- Theorem 5 (arXiv:2510.06581v2, p. 17): for every number of agents `n ≥ 2` there is an instance
with exactly `n` agents (positive weights summing to `1` in decreasing order, nonnegative additive
costs) in which no allocation is better than `(n + √(5n² − 4n))/(2n)`-WMMS. -/
theorem theorem_5 (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∃ (m : ℕ) (I : Instance (Fin n) (Fin m)),
      I.Valid ∧ I.Normalized ∧ Antitone I.w ∧
      NoAllocationBetterThan I
        ((n + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n)) := by sorry

end ChoresWMMS
