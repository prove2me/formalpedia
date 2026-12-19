-- Prove2me | Theorems.hex_ed.hex_9a.Thm_RobustTrust_proposition_1_v2
-- name    : RobustTrust.proposition_1_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:54:53.295678+00:00
-- url     : https://prove2.me/theorems/ed9a65f5-821b-5813-a97d-9b4dafbe16f1
-- title:
--   Proposition 1 (Binary-State Characterization) — existence, uniqueness and robust rationalizability; trust region {μ₀}, the solution of (8)–(9), or [0, 1]
-- statement:
--   Under the Section 4 assumptions and $\alpha\in[0,1]$ there are $\underline\mu,\bar\mu$ such that: if $\alpha\le1/2$, $\underline\mu=\bar\mu=\mu_0$; if $\alpha\in(1/2,1)$, $(\underline\mu,\bar\mu)$ is the unique solution of (8)–(9) with $0\le\underline\mu\le\mu_0\le\bar\mu\le1$; if $\alpha=1$, $[\underline\mu,\bar\mu]=[0,1]$; an optimal strategy exists; and every optimal strategy is equivalent to a robustly rationalizable TRS with trust region $[\underline\mu,\bar\mu]$.
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
--   - reading: Definition 1's clauses for m ∈ T and m ∉ T ('for all' read 'for almost all', fn. 6) → both clauses at every message m ∈ ∆(Ω); P : ∆(Ω) → T an arbitrary function; reason: the misaligned adviser may send any message, so no message is negligible; the proof of Theorem 1 constructs the clauses at every message; Definition 1 does not ask P to be measurable
--   - reading: 'equivalent': together with some corresponding adviser's adversarial strategies, the two strategies induce the same joint distribution over states, types, messages and actions → ∃ β adversarial against σ and β' adversarial against σ' with equal probabilities of {ω} × S for every ω and every measurable S ⊆ Θ × ∆(Ω) × A; reason: literal quantifier (each strategy with its own adversarial strategy); Ω is finite and discrete, so this is equality of the joint laws
--   - reading: Definition 2: σ̂*(m) Bayes-optimal at the interim belief P_β*(·|m) for all m ∈ M → some measurable version p of the posterior (∫_A p(m)(ω) q(dm) = ν_ω(A) for every measurable A, q the message law) with σ̂*(m) Bayes-optimal at p(m) for every m ∈ M; β* adversarial among all reporting strategies and β*(M | s) = 1 for s ∈ M; reason: P_β*(·|m) is a Radon–Nikodym derivative defined only q-almost surely (Appendix A.3, p. 52); the proof of Theorem 2 constructs such a version
--   - encoding: binary beliefs μ ∈ [0, 1] (probability of ω = 1); τ a density on M = [0, 1]; U ∈ C²[0, 1] → Ω = Fin 2 with beliefs binBelief x = (1 − x, x); τ = binTau dens, the image of dens·Lebesgue on [0, 1]; U(x) = indirectU D (binBelief x); U'' = secondDeriv U, derivatives within [0, 1]; reason: same objects; one-sided derivatives at the endpoints of [0, 1]
--   - reading: 'it is unique' → every optimal strategy is equivalent to a robustly rationalizable TRS with the stated trust region; reason: strategies that differ only at messages or types of probability zero induce the same outcomes, so the kernel itself is never unique; read up to the paper's equivalence
--   - reading: b(μ̲, μ̄) of (7), 0/0 at μ̲ = μ̄ → cutoffB V lo hi with value lo at lo = hi; reason: continuous extension b(μ, μ) = μ used by the paper at the diagonal (Appendix A.7, p. 64)
--   - encoding: equations (8)–(9) as quotients → quotient equations together with nonzero denominators; reason: excludes only the undefined 0/0 case
--   - encoding: μ₀, the prior → binPrior dens = ∫₀¹ x τ(x) dx; reason: Bayes-plausibility
--
--   **Formalization Note.** Equations (8)–(9) are
--   $$\frac{\alpha\int_0^{\underline\mu}\mu\,\tau(\mu)\,d\mu+(1-\alpha)\int_b^1\mu\,\tau(\mu)\,d\mu}{\alpha\int_0^{\underline\mu}\tau(\mu)\,d\mu+(1-\alpha)\int_b^1\tau(\mu)\,d\mu}=\underline\mu,\qquad \frac{\alpha\int_{\bar\mu}^1\mu\,\tau(\mu)\,d\mu+(1-\alpha)\int_0^b\mu\,\tau(\mu)\,d\mu}{\alpha\int_{\bar\mu}^1\tau(\mu)\,d\mu+(1-\alpha)\int_0^b\tau(\mu)\,d\mu}=\bar\mu,$$
--   with $b=b(\underline\mu,\bar\mu)$ the cutoff (7). This statement supersedes `RobustTrust.proposition_1`, which was disproved because its Lean definitions of (8)–(9) left the integrals unparenthesized, so that each sum of two integrals was parsed as one nested integral $\alpha\int_0^{\underline\mu}\big(\tau(x)+(1-\alpha)\int_b^1\tau\big)dx$. Here every integral is parenthesized (`eq8_v2`, `eq9_v2`); nothing else is changed.
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Proposition 1, p. 26 (PDF 27); proof Appendix A.6

import Mathlib
import Definitions.hex_17.hex_45.Def_RobustTrust_Binary
import Definitions.hex_f9.hex_01.Def_RobustTrust_Binary_v2

open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Proposition 1 (Binary-State Characterization) (arXiv:2602.09490v3, Proposition 1, p. 26
(PDF 27); proof Appendix A.6). Under the standing assumptions of Section 4 (binary state; the
adviser's posterior has a strictly positive continuous density `τ` on `[0, 1]`; the problem is
regular; `U ∈ C²[0, 1]` with `U'' > 0` on `(0, 1)`): an optimal strategy exists; it is unique and
robustly rationalizable. Its trust region `T = [μ̲, μ̄]` equals the prior `{μ₀}` when `α ≤ 1/2`;
when `α ∈ (1/2, 1)` it is given by the unique solution of the system (8)–(9) with
`μ̲ ≤ μ₀ ≤ μ̄`; when `α = 1`, `T = [0, 1]`.

**Formalization Note.** "Unique" is read up to the paper's equivalence of strategies: every
optimal strategy is equivalent to a robustly rationalizable TRS with the trust region `[μ̲, μ̄]`
(strategies that differ only at messages and types of probability zero cannot be told apart, so
the kernel itself is not unique). `μ₀ = ∫_0^1 x τ(x) dx` (Bayes-plausibility). The system
(8)–(9) is `eq8_v2`, `eq9_v2` of `Def_RobustTrust_Binary_v2`, in which numerator and denominator
are sums of two integrals as printed; this is the only difference from the superseded
`RobustTrust.proposition_1`, whose `eq8`, `eq9` parse each such sum as a single nested integral. -/
theorem proposition_1_v2 (D : DecisionProblem (Fin 2)) (τ : Measure (Belief (Fin 2))) (dens : ℝ → ℝ)
    (hS : IsBinarySetting D τ dens) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ lo hi : ℝ,
      (α ≤ 1 / 2 → lo = binPrior dens ∧ hi = binPrior dens) ∧
      (1 / 2 < α → α < 1 →
        {p : ℝ × ℝ | p ∈ rectD (binPrior dens) ∧ eq8_v2 (secondDeriv (binU D)) dens α p.1 p.2 ∧
          eq9_v2 (secondDeriv (binU D)) dens α p.1 p.2} = {(lo, hi)}) ∧
      (α = 1 → lo = 0 ∧ hi = 1) ∧
      (∃ σ : AgentStrat D, IsOptimal D τ α σ) ∧
      ∀ σ : AgentStrat D, IsOptimal D τ α σ →
        ∃ (σ' : AgentStrat D) (P : Belief (Fin 2) → Belief (Fin 2)),
          IsTRS D σ' (trustInterval lo hi) P ∧ IsRR D τ α σ' ∧ Equivalent D τ α σ σ' := by sorry

end RobustTrust
