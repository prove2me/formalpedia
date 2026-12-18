-- Prove2me | Theorems.hex_f7.hex_16.Thm_PriorAgnosticAgg_corollary_4_1
-- name    : PriorAgnosticAgg.corollary_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:54.784155+00:00
-- url     : https://prove2.me/theorems/f7161c20-ea8c-5ad2-92c9-74404de5dc2b
-- title:
--   Corollary 4.1 — Blackwell-ordered structures: minimax regret (5√5 − 11)/8
-- statement:
--   For Blackwell-ordered information structures (one expert, either one and unknown to the aggregator, is Blackwell more informative than the other) and an unknown state space: every aggregation function $f$ has $\mathrm{Reg}_{\Pi_{BO}}[f] \ge (5\sqrt5 - 11)/8$, i.e. $\inf_f \mathrm{Reg}_{\Pi_{BO}}[f] \ge (5\sqrt5-11)/8$, and there exists a (Borel-measurable) aggregation function $f$ with $\mathrm{Reg}_{\Pi_{BO}}[f] = (5\sqrt5 - 11)/8$.
--
--   Differences from the source:
--   - reading: Π_BO: "we assume without loss of generality that Expert 2 is Blackwell-more-informative than Expert 1" → IsBlackwellOrdered: s₂ is sufficient for (s₁, s₂) with respect to the state, or s₁ is; reason: the aggregator does not know which expert is better informed (proof of Corollary 4.1, p. 18: "the identity is randomized"); under the fixed reading f(x₁, x₂) = x₂ has zero regret, contradicting the corollary
--   - reading: "There exists an aggregation function that achieves Reg_{Π_BO}[f] = (5√5 − 11)/8" → there exists a Borel-measurable aggregation function f with RegBO f = (5√5 − 11)/8; reason: the regret on general signal spaces is an expectation only for measurable f, and the source's f^pre is measurable; requiring it excludes only aggregators whose regret is undefined
--   - encoding: state space Θ = {θ₁, θ₂} ⊂ [0,1] with θ₁ ≤ θ₂, prior λ, information structure π ∈ Δ(Θ × S₁ × S₂) on unspecified signal spaces → states indexed by Bool (false ↦ θ₁, true ↦ θ₂) with 0 ≤ θ₁ ≤ θ₂ ≤ 1, π a probability measure on Bool × S₁ × S₂ (prior = its Bool-marginal) over arbitrary measurable signal spaces S₁, S₂ in a universe u; reason: Lean convention; every source instance is one of these and conversely (θ₁ = θ₂ allowed in both)
--   - encoding: reports x_i(s_i) = Pr_π[ω = 1 | s_i] and benchmark f^Bayes(x(s)) = Pr_π[ω = 1 | s₁, s₂] → x_i = E_π[θ | s_i] and f^Bayes = E_π[θ | s₁, s₂], Mathlib conditional expectations with respect to σ(s_i) and σ(s₁, s₂); reason: given θ the outcome is Bern(θ), so Pr[ω = 1 | ·] = E[θ | ·] (the source uses this, eq. (11), p. 27); versions differ only on null sets, which changes no expectation
--   - encoding: L(f | Θ, π) = E_{(θ,s)∼π, ω∼Bern(θ)}[(f(x(s)) − ω)² − (f^Bayes(x(s)) − ω)²] → the inner expectation over ω ∼ Bern(θ) is written out as θ(y − 1)² + (1 − θ)y² and the outer one is the Bochner integral against π; reason: the expectation of a function of a Bernoulli variable; same value
--   - encoding: aggregation function f : [0,1]² → [0,1] → f : ℝ → ℝ → ℝ with f([0,1]²) ⊆ [0,1] (IsAggFn); values off [0,1]² are unconstrained; reason: reports lie in [0,1] almost surely, so values off the square never affect a regret; every source f extends to such a map
--   - encoding: Reg_Π[f] = sup over Θ ⊂ [0,1]² and π ∈ Π of L(f | Θ, π) (and inf_f of it) → an EReal supremum over all instances (θ₁, θ₂, S₁, S₂, π) in the class (Reg / RegCI / RegBO / RegGen), and an EReal infimum over the subtype of aggregation functions; reason: EReal makes the supremum and infimum total; the indexing set is nonempty, so no junk value arises
-- source:
--   Zhi Chen, Cheng Peng and Wei Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2, Corollary 4.1, p. 17

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u

namespace PriorAgnosticAgg

/-- Corollary 4.1, arXiv:2604.24517v2, p. 17: for Blackwell-ordered information structures (unknown
state space; either expert may be the better informed), `inf_f Reg_{Π_BO}[f] ≥ (5√5 − 11)/8`, and there
exists an aggregation function `f` with `Reg_{Π_BO}[f] = (5√5 − 11)/8`.  The aggregation function of the
existence clause is Borel measurable, so that its regret is a genuine expectation on every signal
space. -/
theorem corollary_4_1 :
    ((((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) ≤ ⨅ f : {f : ℝ → ℝ → ℝ // IsAggFn f}, RegBO.{u} f.1) ∧
      ∃ f : ℝ → ℝ → ℝ, IsAggFn f ∧ Measurable (Function.uncurry f) ∧
        RegBO.{u} f = (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) := by sorry

end PriorAgnosticAgg
