-- Prove2me | Theorems.hex_f1.hex_5e.Thm_UnanimousConsent_theorem_1
-- name    : UnanimousConsent.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:19.591937+00:00
-- url     : https://prove2.me/theorems/f15ec5fb-b8c0-5e0b-b64b-7b9406b4b9ef
-- title:
--   Theorem 1 — limited commitment makes binary tests optimal: every trustworthy test is weakly improved by a binary one proposing under one signal
-- statement:
--   **Theorem 1** (Limited commitment makes simplicity). It is without loss of optimality for the principal to adopt a binary test (a test with two realizable signals; footnote 17: the one-signal, uninformative test counts) and propose the project only under one of the two signals.
--
--   Formally: under the standing assumptions, for every trustworthy outcome $(\tau,P)$ (a Bayes-plausible test with a Borel proposal set) there is a trustworthy outcome $(\tau',P')$ such that $\tau'$ has at most two realizable signals, $P'$ contains at most one of them, and $V(\tau',P')\ge V(\tau,P)$.
--
--   Differences from the source:
--   - encoding: Θ = [−1, 1], G continuous with pdf g, u and v bounded with inf u < 0 < sup u and inf_θ v(θ, λ) < 0 < sup_θ v(θ, λ) → Env.Standing: G a probability measure on ℝ with G(ℝ ∖ Θ) = 0 and G ≪ Lebesgue; u bounded on Θ, v bounded on Θ × Λ, both measurable; some state with u < 0 and some with u > 0 (same for v(·, λ), λ ∈ Λ); reason: the same instances: for bounded functions the inf/sup sign conditions are the existence of such states; measurability is implicit in the paper
--   - reading: a test is (S, σ) with S compact and σ : Θ → Δ(S) measurable, used interchangeably with its posterior distribution (p. 7) → a Bayes-plausible probability measure τ on posteriors (Borel probability measures on ℝ); realizable signals are the support of τ, and (IC-P) is imposed on all pairs of them; reason: the paper uses the posterior formulation interchangeably (p. 7); Definition 1 quantifies over all signals of S
--   - generalization: the principal proposes after signal s iff E_ψ(s)[u] ≥ 0, as in U_t (p. 10) → an outcome carries a Borel proposal set P; trustworthiness forces Π ≥ 0, so P ⊆ {m_u ≥ 0} wherever the proposal is accepted; reason: taking P = {m_u ≥ 0} gives exactly the paper's U_t and Definition 1, so the hypothesis class contains the source's; other choices at m_u = 0 are equilibria of the principal-preferred selection (p. 9)
--   - reading: "propose the project only under one of the two signals", with the principal-preferred equilibrium selected (p. 9) → the improved outcome comes with its own proposal set P′, and P′ meets the realizable signals in at most one point; reason: with P′ forced to {m_u ≥ 0}, a null signal with m_u = 0 would also be proposed on; the free tie choice is the principal-preferred selection
--   - reading: "it is without loss of optimality" to adopt such a test → every trustworthy outcome is weakly improved by a binary one proposing under at most one signal; reason: this is stronger than comparing optimal values and does not presuppose that an optimal general test exists
--   - encoding: binary test: two realizable signals, including the degenerate one-signal test (footnote 17) → IsBinary τ′: the support of τ′ has at most two points; reason: footnote 17 counts the one-signal test as binary
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Theorem 1, p. 10 (PDF 11)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests
import Definitions.hex_5d.hex_ec.Def_UnanimousConsent_Outcomes

open MeasureTheory Set

namespace UnanimousConsent

/-- **Theorem 1** (Limited commitment makes simplicity; arXiv:2405.18521v3, p. 10). It is without
loss of optimality for the principal to adopt a binary test and propose the project only under one
of the two signals: every trustworthy outcome `(τ, P)` (a Bayes-plausible test with a proposal
set) is weakly improved by a trustworthy outcome `(τ', P')` whose test has at most two realizable
signals (footnote 17: the one-signal test counts) and that proposes under at most one of them. -/
theorem theorem_1 (E : Env) (hE : E.Standing) (τ : Measure Posterior) (P : Set Posterior)
    (h : E.IsFeasibleOutcome τ P) :
    ∃ τ' P', E.IsFeasibleOutcome τ' P' ∧ IsBinary τ' ∧ (P' ∩ realizable τ').encard ≤ 1 ∧
      E.value τ P ≤ E.value τ' P' := by sorry

end UnanimousConsent
