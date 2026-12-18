-- Prove2me | Theorems.hex_f4.hex_af.Thm_RobustTrust_bregman_projection
-- name    : RobustTrust.bregman_projection
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:17.337457+00:00
-- url     : https://prove2.me/theorems/f4af3fb2-374b-5f73-abb5-1583d0fd87c0
-- title:
--   Section 3.3, eq. (5) — in regular problems d_σ is the Bregman distance and P is a Bregman projection
-- statement:
--   If the decision problem is regular, every optimal strategy is equivalent to a TRS $\sigma$ with trust region $T$ and projection $P$ such that $d_\sigma(m,\mu)=D_U(m,\mu)=U(m)-U(\mu)-\nabla U(\mu)\cdot(m-\mu)$ for every message $m$ and every $\mu\in T$, and $D_U(m,P(m))\le D_U(m,p)$ for every $m\notin T$ and $p\in T$.
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
--   - reading: Definition 1's clauses for m ∈ T and m ∉ T ('for all' read 'for almost all', fn. 6) → both clauses at every message m ∈ ∆(Ω); P : ∆(Ω) → T an arbitrary function; reason: the misaligned adviser may send any message, so no message is negligible; the proof of Theorem 1 constructs the clauses at every message; Definition 1 does not ask P to be measurable
--   - reading: 'equivalent': together with some corresponding adviser's adversarial strategies, the two strategies induce the same joint distribution over states, types, messages and actions → ∃ β adversarial against σ and β' adversarial against σ' with equal probabilities of {ω} × S for every ω and every measurable S ⊆ Θ × ∆(Ω) × A; reason: literal quantifier (each strategy with its own adversarial strategy); Ω is finite and discrete, so this is equality of the joint laws
--   - encoding: ∇U(μ), the gradient of the degree-one homogeneous extension of U, the unique Bayes-optimal payoff profile at boundary beliefs (fn. 16) → bayesProfile D μ, the payoff profile of a Bayes-optimal private strategy at μ (at every belief); reason: under regularity (i) every Bayes-optimal strategy has the same profile, which is the gradient in the interior (fn. 15–16)
--   - reading: 'under the optimal TRS constructed above … P(m) can be taken to be the Bregman projection' → every optimal strategy is equivalent to a TRS satisfying d_σ = D_U on ∆(Ω) × T and P(m) ∈ argmin_{p∈T} D_U(m, p); reason: the TRS of Corollary 2, combined with identity (5)
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Section 3.3, eq. (5), p. 17 (PDF 18)

import Mathlib
import Definitions.hex_da.hex_6e.Def_RobustTrust_TrustRegion
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- The Bregman projection (arXiv:2602.09490v3, Section 3.3, eq. (5), p. 17 (PDF 18)). If the
agent's problem is regular, `d_σ(m, μ) = D_U(m, μ) = U(m) − U(μ) − ∇U(μ) · (m − μ)` (the Bregman
distance, with `∇U(μ)` the unique Bayes-optimal payoff profile, also at boundary beliefs), and
under the optimal TRS messages outside the trust region are mapped to a Bregman projection:
`P(m) ∈ argmin_{p ∈ T} D_U(m, p)`. Stated as: every optimal strategy is equivalent to a TRS `σ`
with trust region `T` and projection `P` such that `d_σ(m, μ) = D_U(m, μ)` for all `m` and all
`μ ∈ T`, and `D_U(m, P(m)) ≤ D_U(m, p)` for all `m ∉ T`, `p ∈ T`. -/
theorem bregman_projection {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible) (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (hreg : IsRegular D) :
    ∀ σ : AgentStrat D, IsOptimal D τ α σ →
      ∃ (σ' : AgentStrat D) (T : Set (Belief Ω)) (P : Belief Ω → Belief Ω),
        IsTRS D σ' T P ∧ Equivalent D τ α σ σ' ∧
          (∀ m, ∀ μ ∈ T, regret D σ' m μ = bregman D m μ) ∧
          ∀ m ∉ T, ∀ p ∈ T, bregman D m (P m) ≤ bregman D m p := by sorry

end RobustTrust
