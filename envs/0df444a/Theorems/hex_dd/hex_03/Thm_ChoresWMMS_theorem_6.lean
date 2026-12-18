-- Prove2me | Theorems.hex_dd.hex_03.Thm_ChoresWMMS_theorem_6
-- name    : ChoresWMMS.theorem_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:09.760338+00:00
-- url     : https://prove2.me/theorems/dd033e22-e967-5be9-bb94-74b8a385a827
-- title:
--   Theorem 6 — the exact two-agent approximation curve f(α)
-- statement:
--   For every real $\alpha\ge1$, the set of values $\mathrm{opt}(I)$ over all two-agent instances $I$ with $w_1/w_2=\alpha$ (any finite item set, nonnegative costs), where $\mathrm{opt}(I)$ is the least $\rho\ge1$ such that some allocation has $v_i(X_i)\le\rho\,\mathrm{WMMS}_i$ for $i=1,2$, has a greatest element, and it equals $\tfrac12+\tfrac\alpha2$ for $1\le\alpha<\tfrac{\sqrt5+1}2$, $1+\tfrac1{2\alpha}$ for $\tfrac{\sqrt5+1}2\le\alpha<\sqrt2+1$, $\tfrac\alpha2$ for $\sqrt2+1\le\alpha<\sqrt3+1$ and $1+\tfrac1\alpha$ for $\alpha\ge\sqrt3+1$.
--
--   Differences from the source:
--   - encoding: f(α) = max_{I ∈ Σ(α)} min_ρ {ρ | ∃ allocation with v_i(X_i) ≤ ρ WMMS_i} → IsGreatest (worstCaseRatios α) (twoAgentFormula α), opt(I) characterized by IsLeast; reason: states both that the maximum is attained and its value, without a junk-valued sup
--   - reading: min over ρ (range not stated) → least ρ ≥ 1; reason: Definition 1 takes α ≥ 1; without it the minimum need not exist (all-zero costs allow every ρ ≥ 0, or negative ρ when WMMS_i = 0); since every value of the formula is ≥ 1 the maximum is unaffected
--   - encoding: Σ(α): two-agent instances of the model (weights normalized) → any positive weights with w_1 = α w_2 and items Fin m for every m; reason: WMMS is invariant under scaling the weights, so the set of opt values is the same
-- source:
--   arXiv:2510.06581v2, Theorem 6, p. 18

import Definitions.hex_68.hex_23.Def_ChoresWMMS_TwoAgent

namespace ChoresWMMS

/-- Theorem 6 (arXiv:2510.06581v2, p. 18): for every `α ≥ 1`, the worst-case optimal ratio
`f(α) = max_{I ∈ Σ(α)} opt(I)` over two-agent instances with `w_1/w_2 = α` exists (the maximum is
attained) and equals `1/2 + α/2` on `[1, (√5+1)/2)`, `1 + 1/(2α)` on `[(√5+1)/2, √2+1)`, `α/2` on
`[√2+1, √3+1)` and `1 + 1/α` on `[√3+1, ∞)`. -/
theorem theorem_6 (α : ℝ) (hα : 1 ≤ α) :
    IsGreatest (worstCaseRatios α) (twoAgentFormula α) := by sorry

end ChoresWMMS
