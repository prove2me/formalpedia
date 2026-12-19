-- Prove2me | Theorems.hex_f4.hex_4b.Thm_RobustTrust_binary_tre_exists
-- name    : RobustTrust.binary_tre_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:08:07.133839+00:00
-- url     : https://prove2.me/theorems/f44b555b-e258-515a-8bf4-b4653ee2d6c9
-- title:
--   Binary model: a robustly rationalizable trust-interval strategy exists
-- statement:
--   Existence of a robustly rationalizable trust-region strategy in the binary model, with an explicit adversarial strategy and posterior.
--
--   Binary state $\Omega=\{0,1\}$; a belief is identified with $x\in[0,1]$, the probability of state $1$. Assume the standing assumptions of Section 4: the adviser's posterior has a strictly positive continuous density $\tau$ on $[0,1]$, the decision problem is admissible and regular, and the indirect utility $U$ is $C^2$ on $[0,1]$ with $U''>0$ on $(0,1)$. Write $\mu_0=\int_0^1 x\,\tau(x)\,dx$ and $b(\underline\mu,\bar\mu)$ for the cutoff of equation (7) computed with $V=U''$. Let $\alpha\in[0,1]$ and let $(\underline\mu,\bar\mu)$ be one of the following:
--
--   1. $\alpha\le \tfrac12$ and $\underline\mu=\bar\mu=\mu_0$;
--   2. $\tfrac12<\alpha<1$, $0<\underline\mu<\bar\mu<1$ and $\Psi_1(\underline\mu,\bar\mu,\alpha)=\Psi_2(\underline\mu,\bar\mu,\alpha)=0$;
--   3. $\alpha=1$, $\underline\mu=0$ and $\bar\mu=1$.
--
--   Then $(\mu_0,\tau)$ is a Bayes-plausible adviser information structure, and there are an agent strategy $\sigma^*$, a reporting strategy $\beta^*$, an interim-belief map $p$ and a projection $P$ such that
--
--   $$\beta^*(\,\cdot\mid s)(M^{c})=0\ \ (s\in M),\qquad \beta^*\ \text{is adversarial against}\ \sigma^*,\qquad p(m)=P_{\beta^*}(\cdot\mid m),$$
--
--   $\hat\sigma^*(m)$ is Bayes-optimal at $p(m)$ for every message $m$, and $\sigma^*$ is a trust region strategy with trust region $T=[\underline\mu,\bar\mu]$ and projection $P$.
--
--   These are exactly the inputs needed to apply the characterization of optimal strategies via robust rationalizability (Theorem 2 and Theorem 3) in the binary model, which yields Proposition 1.
--
--   **Formalization Note** The witnesses are explicit: $\sigma^*$ plays a Bayes-optimal rule at the clamp of $m$ to $[\underline\mu,\bar\mu]$; $p=P$ is that clamp; and $\beta^*(\cdot\mid s)=\lambda\,\nu_{s}+(1-\lambda)\delta_s$, where $\nu_s$ is the law $\tau$ reweighted by $(\underline\mu-y)^+$ when $s>b$ and by $(y-\bar\mu)^+$ otherwise. Here $\lambda=1$ in case 2 and $\lambda=1/(2(1-\alpha))$ in case 1. In case 3, $\beta^*$ reports truthfully.
-- source:
--   Dworczak & Smolin, Robust Trust, arXiv:2602.09490v3, Proposition 1, p. 26 (PDF 27); existence part of the proof in Appendix A.6 (pp. 61-63, PDF 62-64), construction of the adversarial strategy and equations (8)-(9)

import Mathlib
import Definitions.hex_f9.hex_01.Def_RobustTrust_Binary_v2
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

theorem binary_tre_exists (D : DecisionProblem (Fin 2)) (τ : Measure (Belief (Fin 2)))
    (dens : ℝ → ℝ) (hS : IsBinarySetting D τ dens) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (lo hi : ℝ)
    (hcase : (α ≤ 1 / 2 ∧ lo = binPrior dens ∧ hi = binPrior dens) ∨
      (1 / 2 < α ∧ α < 1 ∧ psi1_v2 (secondDeriv (binU D)) dens α lo hi = 0 ∧
        psi2_v2 (secondDeriv (binU D)) dens α lo hi = 0 ∧ 0 < lo ∧ lo < hi ∧ hi < 1) ∨
      (α = 1 ∧ lo = 0 ∧ hi = 1)) :
    IsAdviserInfo (binBelief (binPrior dens)) τ ∧
      ∃ (σs : AgentStrat D) (βs : ReportStrat (Fin 2)) (p : Belief (Fin 2) → Belief (Fin 2))
        (P : Belief (Fin 2) → Belief (Fin 2)),
        (∀ s ∈ adviserSupport τ, βs.1 s (adviserSupport τ)ᶜ = 0) ∧ IsAdversarial D τ α σs βs ∧
        IsPosterior τ α βs p ∧ (∀ m, IsBayesOptimal D (p m) (privAt D σs m)) ∧
        IsTRS D σs (trustInterval lo hi) P := by sorry

end RobustTrust
