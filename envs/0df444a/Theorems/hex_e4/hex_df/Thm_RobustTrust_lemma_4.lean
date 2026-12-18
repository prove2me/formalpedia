-- Prove2me | Theorems.hex_e4.hex_df.Thm_RobustTrust_lemma_4
-- name    : RobustTrust.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:08.470899+00:00
-- url     : https://prove2.me/theorems/e4df1636-0f98-5251-a9f0-12ea65bcd3a7
-- title:
--   Lemma 4 — a common minimax reporting strategy; saddle point with every optimal strategy
-- statement:
--   There is a reporting strategy $\beta^*$ with $V(\beta^*,\sigma)\le V^*$ for every strategy $\sigma$, and for every optimal $\sigma^*$ the pair is a saddle point: $V(\beta^*,\sigma)\le V(\beta^*,\sigma^*)\le V(\beta,\sigma^*)$ for all $\sigma$, $\beta$.
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Lemma 4, p. 46 (PDF 47)

import Mathlib
import Definitions.hex_fd.hex_1c.Def_RobustTrust_Model
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Lemma 4 (arXiv:2602.09490v3, Lemma 4, p. 46 (PDF 47)). There exists a reporting strategy
`β* ∈ B` such that `V(β*, σ) ≤ V*` for every `σ ∈ Σ`. For any optimal strategy `σ*`, `(β*, σ*)`
is a saddle point: `V(β*, σ) ≤ V(β*, σ*) ≤ V(β, σ*)` for every `σ ∈ Σ`, `β ∈ B` (11). -/
theorem lemma_4 {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible) (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ β : ReportStrat Ω, (∀ σ : AgentStrat D, payoffV D τ α β σ ≤ optValue D τ α) ∧
      ∀ σs : AgentStrat D, IsOptimal D τ α σs →
        ∀ (σ : AgentStrat D) (β' : ReportStrat Ω),
          payoffV D τ α β σ ≤ payoffV D τ α β σs ∧ payoffV D τ α β σs ≤ payoffV D τ α β' σs := by sorry

end RobustTrust
