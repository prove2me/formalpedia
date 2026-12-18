-- Prove2me | Theorems.hex_ea.hex_ce.Thm_UnanimousConsent_theorem_5
-- name    : UnanimousConsent.theorem_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:56.529941+00:00
-- url     : https://prove2.me/theorems/eacea5f6-714b-5fa9-9229-15b0530e0a71
-- title:
--   Theorem 5 — value of screening: all-pessimistic types give the singleton menu {∅}; otherwise an optimal menu has a threshold test and ≤ 2 interval tests
-- statement:
--   **Theorem 5** (Value of screening). In the Section 5 case ($u(\theta)=\theta$, $v(\theta,\lambda)=\lambda-\theta$, $\lambda>0$), suppose the principal can use a menu of tests.
--   (a) If $\Pr[\lambda\ge E[\theta]]=0$, it is optimal to offer a singleton test $\Theta_1^*=\emptyset$.
--   (b) If $\Pr[\lambda\ge E[\theta]]>0$, it is optimal to offer a menu consisting of up to three tests, including one threshold test plus zero, one, or two interval tests.
--
--   Formally: (a) under every admissible screening mechanism, for $F$-a.e. type the accepted proposals have probability $0$ (the project is never launched), and the constant mechanism offering $t_\emptyset$ without proposals is optimal. (b) Some optimal admissible mechanism assigns to every type in $\Lambda$ a deterministic binary test $t_{\Theta_1}$ with a proposal set contained in $\{G(\cdot\mid\Theta_1)\}$, where $\Theta_1$ is either a threshold set $\Theta\cap[\hat\theta,\infty)$ or one of at most two interval sets $\Theta\cap[a,b]$ ($a<b$), and the threshold test is assigned to some type.
--
--   Differences from the source:
--   - encoding: Θ = [−1, 1], G continuous with pdf g, u and v bounded with inf u < 0 < sup u and inf_θ v(θ, λ) < 0 < sup_θ v(θ, λ) → Env.Standing: G a probability measure on ℝ with G(ℝ ∖ Θ) = 0 and G ≪ Lebesgue; u bounded on Θ, v bounded on Θ × Λ, both measurable; some state with u < 0 and some with u > 0 (same for v(·, λ), λ ∈ Λ); reason: the same instances: for bounded functions the inf/sup sign conditions are the existence of such states; measurability is implicit in the paper
--   - encoding: u(θ) = θ, v(θ, λ) = λ − θ, λ > 0 (Section 5, p. 18) → E.IsSec5: these identities on Θ × Λ and 0 < λ for λ ∈ Λ, together with Env.Standing (whose sign condition on v gives λ < 1); reason: only the values on Θ × Λ enter; Λ ⊆ (0, 1) follows as in the paper
--   - reading: the principal offers a menu of tests for the agent to choose from (p. 7, p. 19) → a revelation-principle mechanism: each reported type λ gets an outcome (τ_λ, P_λ), with truthful reporting (IC-A) and each type best-responding to proposals; reason: the paper's own proof (Section A.7, p. 34) uses this reduction
--   - generalization: optimal among menus (the proof reduces to deterministic binary tests) → optimal among all admissible mechanisms of general (posterior-formulation) tests with proposal sets; reason: the comparison class contains the menus of binary tests, so the claim specializes; the reduction is part of the proof
--   - reading: each test in the menu is trustworthy → trustworthy for the principal who knows the reported type: Definition 1 with q replaced by the type's acceptance 1{λ ≥ posterior mean}; reason: after a truthful report the principal knows λ; for a deterministic binary test this is (IC-P″) µ̃ ≤ 0 ≤ µ
--   - encoding: E_λ of the principal's payoff → admissibility includes a.e. measurability in λ of the principal's payoff; reason: makes the expectation defined; it excludes no mechanism with a defined value
--   - reading: (a): "it is optimal to offer a singleton test Θ*₁ = ∅" → the constant mechanism (t_∅, no proposal) is optimal, and under every admissible mechanism the project is launched with probability 0 for F-a.e. type; reason: the paper's reason (pp. 20, 34): a proposal only intensifies the pessimism
--   - reading: (b): "it is optimal to offer a menu of up to three tests, one threshold test plus zero, one or two interval tests" → an optimal mechanism exists whose tests are t_{Θ ∩ [θ̂, ∞)} (assigned to some type) and at most two t_{Θ ∩ [a, b]} with a < b; unserved types get a menu test they reject; proposals only after the proposal signal; reason: existence is part of "it is optimal to offer"; types with p(λ) = 0 choose and reject a menu test
--   - reading: ties in (IC-A) and acceptance → weak inequalities; an indifferent agent accepts; reason: the paper's tie convention (p. 9)
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Theorem 5, p. 19 (PDF 20)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests
import Definitions.hex_5d.hex_ec.Def_UnanimousConsent_Outcomes
import Definitions.hex_c8.hex_7c.Def_UnanimousConsent_Shapes
import Definitions.hex_75.hex_c9.Def_UnanimousConsent_Screening

open MeasureTheory Set

namespace UnanimousConsent

/-- **Theorem 5** (Value of screening; arXiv:2405.18521v3, p. 19). In the Section 5 case
(`u(θ) = θ`, `v(θ, λ) = λ − θ`, `λ > 0`), suppose the principal can use a menu of tests.
(a) If `Pr[λ ≥ E[θ]] = 0`, it is optimal to offer the singleton test `Θ₁* = ∅`: under every
admissible screening mechanism the project is launched with probability `0` (for `F`-a.e. type,
the accepted proposals have probability `0`), and the singleton menu `{t_∅}` without proposals
is an optimal mechanism.
(b) If `Pr[λ ≥ E[θ]] > 0`, it is optimal to offer a menu of up to three tests, one threshold test
plus zero, one or two interval tests: some optimal mechanism assigns to every type a deterministic
binary test from the menu `{t_{Θ ∩ [θ̂, 1]}} ∪ {t_{Θ ∩ [a, b]} : (a, b) ∈ I}` (`|I| ≤ 2`, `a < b`),
the threshold test is assigned to some type, and the principal proposes only after the proposal
signal. -/
theorem theorem_5 (E : Env) (hE : E.Standing) (h5 : E.IsSec5) :
    (E.F (Ici (priorMean E.G)) = 0 →
      (∀ M : Mechanism, M.IsAdmissible E →
        ∀ᵐ l ∂E.F, M.τ l {ψ | ψ ∈ M.P l ∧ 0 ≤ agentGain E.v l ψ} = 0) ∧
      (constMechanism (detTest E.G ∅) ∅).IsOptimal E) ∧
    (0 < E.F (Ici (priorMean E.G)) →
      ∃ M : Mechanism, M.IsOptimal E ∧
        ∃ (t : ℝ) (I : Finset (ℝ × ℝ)), I.card ≤ 2 ∧ (∀ ab ∈ I, ab.1 < ab.2) ∧
          (∃ l ∈ E.Λ, M.τ l = detTest E.G (thresholdSet t)) ∧
          ∀ l ∈ E.Λ, ∃ Θ₁ : Set ℝ,
            (Θ₁ = thresholdSet t ∨ ∃ ab ∈ I, Θ₁ = intervalSet ab.1 ab.2) ∧
            M.τ l = detTest E.G Θ₁ ∧ M.P l ⊆ {condPost E.G Θ₁}) := by sorry

end UnanimousConsent
