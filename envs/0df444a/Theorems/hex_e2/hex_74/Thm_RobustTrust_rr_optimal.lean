-- Prove2me | Theorems.hex_e2.hex_74.Thm_RobustTrust_rr_optimal
-- name    : RobustTrust.rr_optimal
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:40:28.483481+00:00
-- url     : https://prove2.me/theorems/e274f4a4-83a8-5c59-ae7e-3361ad1d24f1
-- title:
--   Section 3.4 — a robustly rationalizable strategy is optimal and forms a saddle point with its adversarial strategy
-- statement:
--   If $\sigma^*$ is robustly rationalizable with adversarial strategy $\beta^*$ (Definition 2: $\beta^*$ sends messages in $M$ and is adversarial against $\sigma^*$, and $\hat\sigma^*(m)$ is Bayes-optimal at the interim belief $P_{\beta^*}(\cdot\mid m)$ for almost every message $m\in M$), then $\sigma^*$ is optimal and $V(\beta^*,\sigma)\le V(\beta^*,\sigma^*)\le V(\beta,\sigma^*)$ for every $\sigma$ and every $\beta$.
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
--   - reading: Definition 2: σ̂*(m) Bayes-optimal at the interim belief P_β*(·|m) for all m ∈ M → some measurable version p of the posterior (∫_A p(m)(ω) q(dm) = ν_ω(A) for every measurable A, q the message law) with σ̂*(m) Bayes-optimal at p(m) for q-almost every m ∈ M (q = msgLaw τ α β*, the message law); β* adversarial among all reporting strategies and β*(M | s) = 1 for s ∈ M; reason: P_β*(·|m) is a Radon–Nikodym derivative defined only q-almost surely (Appendix A.3, p. 52), and footnote 6 reads 'for all m' as 'for almost all m'; the every-message form IsRRWith implies these hypotheses
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Section 3.4, p. 18 (PDF 19)

import Mathlib
import Definitions.hex_1d.hex_08.Def_RobustTrust_Rationalizable
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Robust rationalizability implies optimality (arXiv:2602.09490v3, Section 3.4, p. 18
(PDF 19)). If `σ*` is robustly rationalizable with adversarial strategy `β*` (Definition 2), then
`σ*` is optimal and `(σ*, β*)` is a saddle point of the zero-sum game between the agent and the
misaligned adviser: `V(β*, σ) ≤ V(β*, σ*) ≤ V(β, σ*)` for all `σ`, `β`.

**Formalization Note.** Definition 2's hypothesis is spelled out: `β*` sends messages in `M`, is
adversarial against `σ*` among all reporting strategies, `p` is a version of the interim belief
`P_{β*}(· | m)`, and `σ̂*(m)` is Bayes-optimal at `p(m)` for almost every message `m ∈ M` with
respect to the message law `q* = msgLaw τ α β*` (footnote 6: "for all" means "for almost all").
`IsRRWith σ* β* p` (every `m ∈ M`) implies these hypotheses. -/
theorem rr_optimal {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible) (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (σs : AgentStrat D) (βs : ReportStrat Ω)
    (p : Belief Ω → Belief Ω)
    (hβM : ∀ s ∈ adviserSupport τ, βs.1 s (adviserSupport τ)ᶜ = 0)
    (hadv : IsAdversarial D τ α σs βs) (hp : IsPosterior τ α βs p)
    (hbo : ∀ᵐ m ∂(msgLaw τ α βs), m ∈ adviserSupport τ → IsBayesOptimal D (p m) (privAt D σs m)) :
    IsOptimal D τ α σs ∧ ∀ (σ : AgentStrat D) (β : ReportStrat Ω),
      payoffV D τ α βs σ ≤ payoffV D τ α βs σs ∧ payoffV D τ α βs σs ≤ payoffV D τ α β σs := by sorry

end RobustTrust
