-- Prove2me | Theorems.hex_dd.hex_52.Thm_RobustTrust_theorem_1
-- name    : RobustTrust.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:13.775189+00:00
-- url     : https://prove2.me/theorems/dd52c8d4-7737-525d-83e4-b9c1d0f96591
-- title:
--   Theorem 1 (Trust Region Solution) — an optimal strategy exists and every optimal strategy is equivalent to a TRS with a connected trust region
-- statement:
--   In the general model (finite $\Omega$, full-support prior, compact metric $\Theta$ and $A$, $u$ continuous in $a$ with an integrable envelope, randomized strategies defined at every message, a misaligned adviser who may send any message, any $\alpha\in[0,1]$): an optimal strategy $\sigma^*$ exists, and every optimal strategy is equivalent to a trust region strategy whose trust region $T$ is nonempty, compact and connected.
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
--   - reading: Definition 1's clauses for m ∈ T and m ∉ T ('for all' read 'for almost all', fn. 6) → both clauses at every message m ∈ ∆(Ω); P : ∆(Ω) → T an arbitrary function; reason: the misaligned adviser may send any message, so no message is negligible; the proof of Theorem 1 constructs the clauses at every message; Definition 1 does not ask P to be measurable
--   - reading: 'equivalent': together with some corresponding adviser's adversarial strategies, the two strategies induce the same joint distribution over states, types, messages and actions → ∃ β adversarial against σ and β' adversarial against σ' with equal probabilities of {ω} × S for every ω and every measurable S ⊆ Θ × ∆(Ω) × A; reason: literal quantifier (each strategy with its own adversarial strategy); Ω is finite and discrete, so this is equality of the joint laws
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Theorem 1, p. 13 (PDF 14); proof Appendices A.1–A.2

import Mathlib
import Definitions.hex_da.hex_6e.Def_RobustTrust_TrustRegion
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Theorem 1 (Trust Region Solution) (Dworczak and Smolin, *Robust Trust*, arXiv:2602.09490v3,
Theorem 1, p. 13 (PDF 14); proof Appendices A.1–A.2). An optimal strategy `σ*` exists. Any optimal
strategy is equivalent to a trust region strategy with a connected trust region `T`.

**Formalization Note.** Full model: finite `Ω`, full-support prior, compact metric `Θ` and `A`,
`u` continuous in `a` with an integrable envelope (not bounded), randomized kernel strategies
defined at every message, a misaligned adviser who may send any message, every `α ∈ [0, 1]`.
The trust region is nonempty and compact (part of `IsTRS`) and connected. -/
theorem theorem_1 {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible) (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    (∃ σ : AgentStrat D, IsOptimal D τ α σ) ∧
      ∀ σ : AgentStrat D, IsOptimal D τ α σ →
        ∃ (σ' : AgentStrat D) (T : Set (Belief Ω)) (P : Belief Ω → Belief Ω),
          IsTRS D σ' T P ∧ IsConnected T ∧ Equivalent D τ α σ σ' := by sorry

end RobustTrust
