-- Prove2me | Theorems.hex_e9.hex_14.Thm_PriorAgnosticIC_theorem_4_2
-- name    : PriorAgnosticIC.theorem_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:20.057129+00:00
-- url     : https://prove2.me/theorems/e914d8a6-5ca9-56ee-ac7d-470bafd57773
-- title:
--   Theorem 4.2 — weighted external regret implies an incentive-compatible Bayes $\epsilon$-Nash equilibrium (corrected: $\eta$ is $+\infty$ unless its denominator is positive)
-- statement:
--   Let $T$ agents have reward beliefs $\mathcal P^i$ (with reward models $\kappa^i$) and temporal beliefs $\mathcal D^i$ that all satisfy Assumptions 4.1 and 4.2 with parameters $(\alpha,\Delta,\rho)$, $\alpha,\Delta>0$, and let $K=|A|$. If a bandit algorithm $\mathcal A$ guarantees expected $\mathcal D^i$-weighted external regret $R_i$ for every $i\in[T]$, then $\mathcal A$ implements an incentive-compatible Bayes $\epsilon$-Nash equilibrium with error term for agent $i$ $\epsilon_i=\min\{\eta_\Psi,\eta_\Phi,1\}$, where $N_i=R_i+2\rho\Phi(\mathcal D^i)+2\sqrt{2W_2(\mathcal D^i)\ln(2K)}$, $\eta_\Psi=\dfrac{N_i(\Delta-2\rho\Psi_{\max}(\mathcal D^i))}{\alpha(\Delta-2\rho\Psi_{\max}(\mathcal D^i)-R_i-2\sqrt{2W_2(\mathcal D^i)\ln(2K)})}$ and $\eta_\Phi=\dfrac{N_i\Delta}{\alpha(\Delta-2\rho\Phi(\mathcal D^i)-R_i-2\sqrt{2W_2(\mathcal D^i)\ln(2K)})}$, each read as $+\infty$ unless its denominator is positive: for every agent $i$, every deviation $\sigma':A\to A$ and every recommendation $a$ of positive probability, $E[\mu_{\tau_i,a}\mid I_{\tau_i}=a,\sigma^*_{-i}]\ge E[\mu_{\tau_i,\sigma'(a)}\mid I_{\tau_i}=a,\sigma^*_{-i}]-\epsilon_i$.
--
--   Differences from the source:
--   - correction: η_Ψ(T), η_Φ(T) are well-defined only if they are positive; otherwise they are interpreted as +∞ → each η is the printed fraction when its denominator is positive and +∞ otherwise; reason: the printed convention is false when Δ̃ = Δ − 2ρΨ_max(D_i) < 0 (numerator and denominator of η_Ψ both negative). Counterexample: K = 2, T = 2, D_i uniform on {1, 2} (Ψ_max = Φ = W_2 = 1/2), P_i = ½δ_{µ≡(1,0)} + ½δ_{µ≡(0,1)} with deterministic rewards, α = Δ = 1/2, ρ = 1 (Δ̃ = −1/2); the algorithm recommends b at t = 1 and a at t = 2 iff it observed u_1(b) = 1, so its D-weighted swap and external regret are at most 1 = R; printed with ρ = 0.51 (Δ̃ = −0.01): η_Ψ ≈ 0.023, η_Φ = +∞, ε ≈ 0.023, while Pr(I_τ = a) = 1/4 > 0 and E[µ_{τ,b} − µ_{τ,a} | I_τ = a] = 1. The proof (p. 17: 'each inequality holds iff the right-hand-side is positive', from Lemma 4.5's hypothesis Δ̃ > 0) supports the repair; with R = 0 the repair gives η = 0 where the printed convention gives +∞
--   - reading: A implements an IC Bayes ε-Nash equilibrium of the recommendation game (Definitions 3.8-3.9, full arrival beliefs T^i) → for every agent i, every deviation σ' : A → A and every recommendation a with Pr(I_τ = a) > 0, E[µ_{τ,σ'(a)} | I_τ = a] − ε_i ≤ E[µ_{τ,a} | I_τ = a], all expectations at the compliant profile over µ ∼ P_i, rewards ∼ κ_i(µ), the algorithm's randomness and τ ∼ D_i independent; reason: Remark 3.1 (p. 8) and the proof of Theorem 4.1 (p. 17): at σ* the law of the run does not depend on who arrives when, so only (P_i, D_i) matter and agent i's interim payoff is computed this way
--   - generalization: A guarantees expected D_i-weighted external regret (the environment may be an adaptive adversary, p. 5) → the expected D_i-weighted external regret of compliant play is at most R_i against every reward sequence u ∈ ([0,1]^A)^T fixed in advance; reason: a weaker hypothesis: a guarantee against adaptive adversaries implies it, so the Lean theorem specializes to the paper's
--   - encoding: conditional expectations E[· | I_τ = a, σ*_{−i}] for recommendations of nonzero probability → E[(·) 1[I_τ = a]] / Pr(I_τ = a) under the premise 0 < Pr(I_τ = a); reason: definition of conditional expectation on an event of positive probability; the paper's own equation (2)
--   - encoding: Assumption 4.2 for each realization µ in the support of P → P-almost every µ is ρ-slow; reason: the ρ-slow set is closed, so the support condition and the almost-sure condition agree
--   - encoding: given µ, the reward of a on day t is drawn independently each day from a distribution with mean µ_{t,a} → the agent's reward model is a Markov kernel κ sending µ ∈ ([0,1]^A)^T to a product over rounds of laws on [0,1]^A with means µ_t (any such laws); reason: the paper fixes only the means; the kernel quantifies over every choice of laws, measurable in µ so that the expectation over µ ∼ P is defined
--   - encoding: a randomized recommendation algorithm with bandit feedback → behavioural conditionals prob t (past recommendations) (past observed rewards) : a probability vector on A, measurable in the observed rewards; reason: every randomized algorithm induces such conditionals against rewards fixed in advance; measurability makes the expectations over random rewards defined
--   - encoding: a fixed set A of K actions → a finite nonempty type A, K = card A; reason: K = 0 admits no recommendation algorithm; the maxima over a and ϕ need a nonempty A
--   - encoding: gap_{µ,D}(a) = min_{b≠a} E_D[µ_{t,a} − µ_{t,b}] (an empty minimum when K = 1) → Finset.inf over b ≠ a in WithTop ℝ, which is +∞ when a is the only action; reason: the empty minimum is read as +∞; for K = 1 Assumption 4.1 then reads α ≤ 1 and the conclusion is trivial (σ'(a) = a), and no instance with K ≥ 2 changes
--   - encoding: rounds t ∈ [T] = {1, …, T} → rounds t : Fin T = {0, …, T−1}; reason: index shift; only differences |t − s| and the order enter
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Theorem 4.2, p. 17 (PDF 17)

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_c4.hex_76.Def_PriorAgnosticIC_IsRewardModel
import Definitions.hex_98.hex_09.Def_PriorAgnosticIC_ExtRegretGuarantee
import Definitions.hex_d8.hex_4d.Def_PriorAgnosticIC_IsApproxICAgent
import Definitions.hex_62.hex_2c.Def_PriorAgnosticIC_Assumption41
import Definitions.hex_4d.hex_89.Def_PriorAgnosticIC_etaVal

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace PriorAgnosticIC

/-- **Theorem 4.2 (External Regret ⟹ IC-BNE), with the corrected `+∞` convention.** Let `T`
agents have reward beliefs `P i`, reward models `κ i` and temporal beliefs `D i` all satisfying
Assumptions 4.1 and 4.2 with `(α, Δ, ρ)`, `α, Δ > 0`. If the bandit algorithm `alg` guarantees
expected `D i`-weighted external regret `R i` for every agent `i`, then compliance is an
incentive-compatible Bayes `ε`-Nash equilibrium with error for agent `i`
`ε_i = min{η_Ψ, η_Φ, 1}`, with `N_i = R_i + 2ρΦ(D_i) + 2√(2W_2(D_i) ln 2K)`,
`η_Ψ = N_i Δ̃_i / (α(Δ̃_i − R_i − 2√(2W_2(D_i) ln 2K)))`, `Δ̃_i = Δ − 2ρΨ_max(D_i)`,
`η_Φ = N_i Δ / (α(Δ − 2ρΦ(D_i) − R_i − 2√(2W_2(D_i) ln 2K)))`, each `η` read as `+∞` unless its
denominator is positive.

arXiv:2602.20465v1, Theorem 4.2, p. 17 (PDF 17). -/
theorem theorem_4_2 {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (α Δ ρ : ℝ) (hα : 0 < α) (hΔ : 0 < Δ)
    (P : Fin T → Measure (Fin T → A → ℝ)) (κ : Fin T → Kernel (Fin T → A → ℝ) (Fin T → A → ℝ))
    (D : Fin T → Fin T → ℝ)
    (hP : ∀ i, IsRewardBelief (P i)) (hκ : ∀ i, IsRewardModel (κ i))
    (hD : ∀ i, IsTemporalBelief (D i))
    (h41 : ∀ i, Assumption41 (P i) (D i) α Δ) (h42 : ∀ i, Assumption42 (P i) ρ)
    (alg : BanditAlg A) (R : Fin T → ℝ) (hR : ∀ i, ExtRegretGuarantee alg (D i) (R i)) :
    ∀ i : Fin T, IsApproxICAgent alg (P i) (κ i) (D i)
      (epsExt (Fintype.card A) α Δ ρ (D i) (R i)) := by sorry

end PriorAgnosticIC
