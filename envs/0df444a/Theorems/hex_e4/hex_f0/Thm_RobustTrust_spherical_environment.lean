-- Prove2me | Theorems.hex_e4.hex_f0.Thm_RobustTrust_spherical_environment
-- name    : RobustTrust.spherical_environment
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:40:25.551255+00:00
-- url     : https://prove2.me/theorems/e4f0317a-5406-5e4c-8b8e-7867bb4f0965
-- title:
--   Appendix B.2.2 — spherical environments: a robustly rationalizable solution with ball trust region of radius r*(α) given by (30)
-- statement:
--   In the spherical environment ($U(\mu)=\tilde U(\|\mu-\mu_0\|)$, adviser belief rotationally symmetric on the ball of radius $r_0$ inside the simplex with radial density $\tau(r)$) there is $r^*:[0,1]\to[0,r_0]$ such that: for every $\alpha\in[0,1]$ some optimal, robustly rationalizable TRS has trust region $\{\|\mu-\mu_0\|\le r^*(\alpha)\}$; (30) has no solution in $[0,r_0]$ for $\alpha<1/2$; $r^*=0$ for $\alpha\le1/2$ and $r=0$ solves (30) at $\alpha=1/2$; for $\alpha\in(1/2,1)$, $r^*(\alpha)$ is the unique solution of (30) in $[0,r_0]$; $r^*$ is strictly increasing on $[1/2,1]$; $r^*(1)=r_0$; and for uniform $\tau$ on $[0,r_0]$, $r^*(\alpha)=\frac{1-\sqrt{1+\alpha-2\alpha^2}}{\alpha}r_0$ for $\alpha\ge1/2$.
--
--   Differences from the source:
--   - encoding: adviser's signal π : Ω → ∆(S), signals identified with posteriors, τ their distribution → adviser information (μ₀, τ): τ a probability measure on ∆(Ω) with barycenter μ₀ of full support (IsAdviserInfo); the state–posterior joint law is s(ω) τ(ds); reason: posterior identification of p. 9; μ₀(ω) π(ds | ω) = s(ω) τ(ds), the same joint law of (ω, s)
--   - encoding: misaligned strategy β : M → ∆(∆(Ω)) → a Markov kernel on all of ∆(Ω) (ReportStrat); reason: only τ-almost-every value of β enters any payoff and every kernel on M extends to ∆(Ω)
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
--   - encoding: V(σ) = inf_β V(β, σ), V* = sup_σ V(σ), optimal σ* attains V* → real ⨅/⨆ over all kernels; IsOptimal σ: V(σ') ≤ V(σ) for every σ'; reason: the families are nonempty and bounded under the standing assumptions, so these are the true inf/sup; attaining the sup is the same as dominating every strategy
--   - reading: Definition 1's clauses for m ∈ T and m ∉ T ('for all' read 'for almost all', fn. 6) → both clauses at every message m ∈ ∆(Ω); P : ∆(Ω) → T an arbitrary function; reason: the misaligned adviser may send any message, so no message is negligible; the proof of Theorem 1 constructs the clauses at every message; Definition 1 does not ask P to be measurable
--   - reading: Definition 2: σ̂*(m) Bayes-optimal at the interim belief P_β*(·|m) for all m ∈ M → some measurable version p of the posterior (∫_A p(m)(ω) q(dm) = ν_ω(A) for every measurable A, q the message law) with σ̂*(m) Bayes-optimal at p(m) for every m ∈ M; β* adversarial among all reporting strategies and β*(M | s) = 1 for s ∈ M; reason: P_β*(·|m) is a Radon–Nikodym derivative defined only q-almost surely (Appendix A.3, p. 52); the proof of Theorem 2 constructs such a version
--   - reading: 'symmetrically distributed over a ball C … with radial density τ(r)' → the law of s − μ₀ is invariant under every linear isometry of ℝ^Ω fixing the all-ones vector, and ‖s − μ₀‖ has density τ(r) on [0, r₀]; reason: rotational symmetry in the hyperplane, as equation (30) and the uniform example use
--   - encoding: U(μ) = Ũ(‖μ‖) twice continuously differentiable with Ũ'' > 0 (centered coordinates) → indirectU D μ = Ũ(‖μ − μ₀‖) for every belief μ, Ũ even and C², Ũ'' > 0 on [0, ∞); reason: centered coordinates; evenness encodes Ũ'(0) = 0
--   - reading: 'there exists a robustly rationalizable solution in which the trust region is the ball' → for every α ∈ [0, 1], some strategy that is a TRS with the ball as trust region, robustly rationalizable and optimal; reason: a solution is an optimal strategy (robust rationalizability implies optimality, Section 3.4)
--   - reading: (30) 'does not admit a solution' (α < 1/2) / 'admits a unique solution' (α ∈ (1/2, 1)) → no solution, resp. a unique solution, among radii r ∈ [0, r₀]; reason: radii of balls inside C
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Appendix B.2.2, pp. 73–74 (PDF 74–75)

import Mathlib
import Definitions.hex_c0.hex_49.Def_RobustTrust_Extensions
import Definitions.hex_1d.hex_08.Def_RobustTrust_Rationalizable
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Spherical environments (arXiv:2602.09490v3, Appendix B.2.2, pp. 73–74 (PDF 74–75)). In the
spherical environment (`U(μ) = Ũ(‖μ − μ₀‖)`, adviser's belief rotationally symmetric on the ball
`C` of radius `r₀` with radial density `τ(r)`) there is, for every `α ∈ [0, 1]`, a robustly
rationalizable (hence optimal) solution whose trust region is the ball of radius `r*(α)`, where:
equation (30) has no solution for `α < 1/2` and then `r*(α) = 0`; at `α = 1/2`, `r* = 0` solves
(30); for `α ∈ (1/2, 1)`, (30) has a unique solution `r*(α)`; `r*` is strictly increasing in
`α`; `r*(1) = r₀`; and for uniform `τ` on `[0, r₀]`,
`r*(α) = (1 − √(1 + α − 2α²))/α · r₀` for `α ≥ 1/2`.

**Formalization Note.** Uniqueness and nonexistence of solutions of (30) are over
`r ∈ [0, r₀]`; `r*(α) = 0` is stated for all `α ≤ 1/2`, and monotonicity on `[1/2, 1]`. -/
theorem spherical_environment {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω)
    (τ : Measure (Belief Ω)) (μ₀ : Belief Ω) (Ut : ℝ → ℝ) (r₀ : ℝ) (τr : ℝ → ℝ)
    (hS : IsSphericalSetting D τ μ₀ Ut r₀ τr) :
    ∃ rstar : ℝ → ℝ,
      (∀ α ∈ Icc (0 : ℝ) 1, rstar α ∈ Icc 0 r₀ ∧
        ∃ (σ : AgentStrat D) (P : Belief Ω → Belief Ω),
          IsTRS D σ (ballRegion μ₀ (rstar α)) P ∧ IsRR D τ α σ ∧ IsOptimal D τ α σ) ∧
      (∀ α : ℝ, α < 1 / 2 → ∀ r ∈ Icc 0 r₀, ¬ eq30 τr r₀ α r) ∧
      (∀ α ∈ Icc (0 : ℝ) (1 / 2), rstar α = 0) ∧
      eq30 τr r₀ (1 / 2) 0 ∧
      (∀ α ∈ Ioo (1 / 2 : ℝ) 1, eq30 τr r₀ α (rstar α) ∧
        ∀ r ∈ Icc 0 r₀, eq30 τr r₀ α r → r = rstar α) ∧
      StrictMonoOn rstar (Icc (1 / 2 : ℝ) 1) ∧ rstar 1 = r₀ ∧
      ((∀ s ∈ Icc 0 r₀, τr s = 1 / r₀) →
        ∀ α ∈ Icc (1 / 2 : ℝ) 1, rstar α = (1 - √(1 + α - 2 * α ^ 2)) / α * r₀) := by sorry

end RobustTrust
