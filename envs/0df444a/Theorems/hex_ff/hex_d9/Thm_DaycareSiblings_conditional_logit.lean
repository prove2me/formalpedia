-- Prove2me | Theorems.hex_ff.hex_d9.Thm_DaycareSiblings_conditional_logit
-- name    : DaycareSiblings.conditional_logit
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:16.014931+00:00
-- url     : https://prove2.me/theorems/ffd950b5-cfe1-54e6-b9df-4033ef2fb327
-- title:
--   Section 5.3 — conditional logit probability of the utility-maximizing tuple
-- statement:
--   Fix the household random coefficient $\nu_f$, so the systematic utilities $V_{f,\delta'}$ are constants, and fix the finite personalized choice set $A=\mathcal A_f(e_f,\mu)$. If the tuple shocks are i.i.d. unit-scale Type I extreme value, then for every $\delta\in A$ the probability that $\delta$ is the utility-maximizing tuple of $A$ is
--   $$\Pr\big(V_{f,\delta'}+\varepsilon_{f,\delta'}<V_{f,\delta}+\varepsilon_{f,\delta}\ \ \forall\delta'\in A\setminus\{\delta\}\big)=\frac{\exp V_{f,\delta}}{\sum_{\delta'\in A}\exp V_{f,\delta'}}.$$
--   By the discrete-choice implication of stability (Goal 1), this is the conditional probability that $\mu(f)=\delta$.
--
--   Differences from the source:
--   - generalization: systematic utilities V_{f,δ′}(ν_f; ϑ) of equation (1) → an arbitrary real vector V : T → ℝ on the tuples; reason: the logit formula holds for every vector of systematic utilities; (1) at a fixed ν_f is an instance
--   - reading: ℙ(· | ν_f, Z̃_f, e_f, 𝒜_f(e_f, μ); ϑ) → a probability measure P under which the shocks are i.i.d. standard Gumbel, with V and A fixed; reason: given ν_f and the conditioning variables, V and 𝒜_f are fixed, and by the conditional-independence assumption the shocks keep their i.i.d. law
--   - reading: ℙ(δ = μ(f) | …) = ℙ(δ = arg max_{δ′∈𝒜_f} u_{f,δ′} | …) → the event that δ ∈ A strictly beats every other δ′ ∈ A; reason: the first equality is the discrete-choice implication of stability (Goal 1); the milestone is the second equality
-- source:
--   Kuno, Moriwaki, Takenami, Daycare Matching with Siblings: Social Implementation and Welfare Evaluation, arXiv:2604.13597v4, Conditional logit choice probability (Section 5.3), p. 18

import Mathlib
import Definitions.hex_6d.hex_2e.Def_DaycareSiblings_RandomUtility

/-!
# Conditional logit choice probability (Section 5.3)

Kuno, Moriwaki and Takenami, arXiv:2604.13597v4, Conditional logit choice probability
(Section 5.3), p. 18 (PDF 19): "Given that the tuple-level taste shocks are independently and
identically distributed according to a Type I extreme-value distribution, this conditional
probability is `ℙ(δ = μ(f) | ν_f, Z̃_f, e_f, 𝒜_f(e_f, μ); ϑ) = ℙ(δ = arg max_{δ′ ∈ 𝒜_f(e_f,μ)} u_{f,δ′} | …)
= exp(V_{f,μ(f)}(ν_f; ϑ)) / Σ_{δ′ ∈ 𝒜_f(e_f,μ)} exp(V_{f,δ′}(ν_f; ϑ))`."
-/

open MeasureTheory ProbabilityTheory

namespace DaycareSiblings

/-- **Conditional logit choice probability** (Section 5.3, p. 18).

Fix the random coefficient `ν_f` (so the systematic utilities `V_{δ′}` are constants) and the finite
personalized choice set `A = 𝒜_f(e_f, μ)` of tuples. If the tuple shocks `(ε_{δ′})` are i.i.d. unit-scale
Type I extreme value (standard Gumbel), then for every `δ ∈ A` the probability that `δ` is the
utility-maximizing tuple of `A`, i.e. `V_{δ′} + ε_{δ′} < V_δ + ε_δ` for all `δ′ ∈ A`, `δ′ ≠ δ`, equals
`exp(V_δ) / Σ_{δ′ ∈ A} exp(V_{δ′})`. -/
theorem conditional_logit {Ω T : Type*} [MeasurableSpace Ω] [DecidableEq T]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : T → Ω → ℝ) (hε : IsIIDStdGumbel P ε)
    (A : Finset T) (V : T → ℝ) (δ : T) (hδ : δ ∈ A) :
    P {ω | ∀ δ' ∈ A, δ' ≠ δ → V δ' + ε δ' ω < V δ + ε δ ω} =
      ENNReal.ofReal (Real.exp (V δ) / ∑ δ' ∈ A, Real.exp (V δ')) := by sorry

end DaycareSiblings
