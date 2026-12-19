-- Prove2me | Theorems.hex_f2.hex_e4.Thm_SelDisclosure_theorem_3_v2
-- name    : SelDisclosure.theorem_3_v2
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:33:14.382046+00:00
-- url     : https://prove2.me/theorems/f2e4ae71-1eb4-5f3d-9d2f-a97d7f5bd911
-- title:
--   Theorem 3 — existence and essential uniqueness of the imitation equilibrium (corrected: support clause for imitators)
-- statement:
--   **Theorem 3 (Existence and uniqueness).** In the main-text model (state-independent data-mass density $g$, continuous, supported on $[0,1]$, $g(1)=0$, infinitely left-differentiable) there exists an essentially unique imitation equilibrium, implemented by the burden of proof $\hat\mu_k(u)=\min\{\mu:\hat u_k(\mu)\ge u\}$, with outcome $\hat{\mathbf u}$ such that
--   1. $\hat u_j(\mu)$ is continuous and weakly increasing in $\mu\in(0,1]$ for all $j$;
--   2. every type $\mu f_j$ with $\mu\in(0,1]$ and $\theta_j<\hat u_j(\mu)$ sends, with probability one, a message $\mu'f_k$ with $\mu'=\hat\mu_k(\hat u_k(\mu/r_j(k)))$ and $\theta_k\in A_j(\mu)$.
--
--   Essential uniqueness: any two imitation equilibria have the same outcome $\hat u_j(\mu)$ ($\mu\in(0,1]$, all $j$) and the same posterior mean at almost every message that is on path in both.
--
--   **Standing assumptions and equilibrium notion.** The game is *regular* (`Regular`): every state has positive prior probability, distinct states have distinct distributions ($f_j\ne f_k$ for $j\ne k$), and the data-mass density is positive on $(0,1)$. An *imitation equilibrium* is a perfect Bayesian equilibrium that satisfies Definition 2.1(a) for every type and Definition 2.1(b) for every type holding a positive mass of data, $\mu\in(0,1]$ (`IsImitationEq_v2`).
--
--   Differences from the source:
--   - correction: Theorem 3/15 part 2: σ*(μ f_j) is supported on {μ' f_k : μ' = μ̂_k(û_k(μ/r_j(k))), θ_k ∈ A_j(μ)} for every type μ f_j → the support property for every masquerading type (θ_j < û_j(μ)); types with û_j(μ) ≤ θ_j report μ f_j with probability one by Definition 2.1(b), built into `IsImitationEq_v2`; reason: as printed the clause is false for truthful types: A_J(μ) = ∅ (no k > J), and no probability measure is supported on ∅; Definition 2.1(b) (PDF 8) and Appendix A (PDF 30: σ(μ̂_k(u) f_k | μ̂_k(u) f_k) = 1) show the clause describes imitators; excluded cases: none (truthful types are covered by Definition 2.1(b))
--   - reading: essentially unique (footnote 12: β* is uniquely determined, σ* up to payoff-irrelevant mixing probabilities) → any two imitation equilibria have the same outcome and the same posterior mean E_{β(·|m)}[θ] for (msgLaw σ₁ ⊓ msgLaw σ₂)-almost every message; reason: Definition 2.1 leaves beliefs at off-path messages free, so β* can only be determined on path; at on-path messages the payoff-relevant part of β* is its mean; strategies of two equilibria with the same outcome differ only in how types mix among payoff-maximizing messages, which is what sender optimality already says
--   - reading: burden of proof μ̂ : [0, θ_J] → ℝ^J → μ̂_k(u) ∈ ℝ ∪ {+∞} (`WithTop ℝ`) for every real u, +∞ when no μ ∈ [0,1] has û_k(μ) ≥ u; reason: the printed domain presumes θ_1 ≥ 0 (Appendix A even says û_k has range [0, θ_k]); Appendix A uses μ̂_k(v) = ∞ when θ_k ≤ v; only values at payoffs in [θ_1, θ_J] occur in the statement
--   - encoding: outcome u_σ(t) = payoff of the best feasible message (max) → `outcomeAt`: supremum of E_{β(·|m)}[θ] over feasible m; reason: equal whenever the maximum exists, which sender optimality guarantees for every type
--   - correction: standing assumptions left implicit in the source (every state has positive prior probability; distinct states have distinct $f_j$, 'any nonzero measure of data fully informs the sender of the state'; $g$ 'supported on $[0,1]$') → the hypothesis `Regular`: $\beta_0(\theta_j)>0$ for all $j$, $f$ injective, $g_j>0$ on $(0,1)$; reason: with a zero-probability state, or a range of data masses of density zero, Bayes' rule leaves the beliefs at the corresponding datasets free and the imitation equilibrium outcome is not unique; with $f_j=f_k$ two states share their datasets and a type cannot 'play a message other than its own dataset' by imitating the other state; excluded cases: priors without full support, $f_j=f_k$ for some $j\ne k$, densities vanishing inside $(0,1)$
--   - correction: Definition 2.1(b) for every type $\mu f_j$, $\mu\in[0,1]$ → for every type with $\mu\in(0,1]$ (`IsImitationEq_v2`), and the outcome $\hat u_j(\mu)$ is asserted for $\mu\in(0,1]$; reason: the type with no data can only send the empty message, so it cannot play a message other than its own dataset; clause (b) at $\mu=0$ forces the posterior mean at the empty message down to $\theta_1$, hence $\hat u_j(0)=\theta_1$ for all $j$, which contradicts continuity of $\hat u_j$ at $0$ whenever types with little data earn more than $\theta_1$; without it, $\hat u_j(0)$ is the posterior mean at the empty message, which is off path and not determined by the equilibrium; excluded cases: $\mu=0$ (a set of types of prior mass zero)
--
--   **Formalization Note.** This statement supersedes `SelDisclosure.theorem_3`, which was disproved as formalized (the counterexample uses a prior that gives a state probability zero, where Bayes' rule leaves beliefs free). The definitions `Regular`, `IsImitationEq_v2` and `frontier_v2` are in `Def_SelDisclosure_IsImitationEq_v2`; all other definitions are unchanged.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Theorem 3, p. 14 (PDF 15), with footnote 12

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
import Definitions.hex_3c.hex_57.Def_SelDisclosure_burden

open MeasureTheory ProbabilityTheory

namespace SelDisclosure

/-- **Theorem 3** (Existence and uniqueness; Gao, arXiv:2204.07191v3, Theorem 3, p. 14
(PDF 15), with footnote 12). In the main-text model (state-independent data-mass density `g`,
continuous on `[0,1]`, `g(1) = 0`, infinitely left-differentiable) an imitation equilibrium
exists, implemented by the burden of proof `μ̂_k(u) = min{μ : û_k(μ) ≥ u}`, with
1. every `û_j` continuous and weakly increasing on `[0,1]`;
2. every masquerading type `μ f_j` (`θ_j < û_j(μ)`) sending, with probability one, a message
   `μ' f_k` with `μ' = μ̂_k(û_k(μ / r_j(k)))` and `θ_k ∈ A_j(μ)`;
and it is essentially unique: any two imitation equilibria have the same outcome
`û_j(μ)` (`μ ∈ [0,1]`, all `j`) and the same posterior mean at almost every message that is on
path in both.

Formalization note: clause 2 is stated for masquerading types (as printed it would also
constrain truthful types, for which it is false: `A_J(μ) = ∅`); "essentially unique" is read as
uniqueness of the outcome and of on-path posterior means (beliefs at off-path messages are not
pinned down by Definition 2.1, and strategies are only determined up to mixing among
payoff-maximizing messages).

**Formalization Note (v2).** The game is assumed regular (`Regular`: positive prior on every
state, pairwise distinct `f_j`, `g_j > 0` on `(0,1)`), the equilibrium notion is
`IsImitationEq_v2` (Definition 2.1(b) only for types with `μ ∈ (0,1]`), and outcomes are asserted
for `μ ∈ (0,1]`: the value `û_j(0)` is the posterior mean at the empty message, which an
equilibrium does not determine. Supersedes `theorem_3`. -/
theorem theorem_3_v2 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (hreg : Regular G) :
    (∃ (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ),
      IsImitationEq_v2 G σ β ∧
      (∀ j : Fin J, ContinuousOn (uhat G β j) (Set.Ioc 0 1) ∧
        MonotoneOn (uhat G β j) (Set.Ioc 0 1)) ∧
      ∀ j : Fin J, ∀ μ ∈ Set.Ioc (0 : ℝ) 1, G.θ j < uhat G β j μ →
        σ (μ, j) {m | ∃ k ∈ targets G β j μ, ∃ μ' : ℝ,
          burden G β k (uhat G β k (imitMass G j k μ)) = (μ' : WithTop ℝ) ∧
          m = dataset G (μ', k)}ᶜ = 0) ∧
    ∀ (σ₁ : Kernel (ℝ × Fin J) (D → ℝ)) (β₁ : (D → ℝ) → Fin J → ℝ)
      (σ₂ : Kernel (ℝ × Fin J) (D → ℝ)) (β₂ : (D → ℝ) → Fin J → ℝ),
      IsImitationEq_v2 G σ₁ β₁ → IsImitationEq_v2 G σ₂ β₂ →
        (∀ j : Fin J, ∀ μ ∈ Set.Ioc (0 : ℝ) 1, uhat G β₁ j μ = uhat G β₂ j μ) ∧
        ∀ᵐ m ∂(msgLaw G σ₁ ⊓ msgLaw G σ₂), postMean G β₁ m = postMean G β₂ m := by sorry

end SelDisclosure
