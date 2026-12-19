-- Prove2me | Theorems.hex_e1.hex_1f.Thm_ReputationExit_proposition_3_uhc_near_static
-- name    : ReputationExit.proposition_3_uhc_near_static
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:40:26.451313+00:00
-- url     : https://prove2.me/theorems/e11f4458-b395-512f-8b17-ef607185e1e6
-- title:
--   Proposition 3 proof: upper hemicontinuity of $N$ at $\beta=0$, $\sup_{N(\beta c^*)}|F-\rho|\to0$
-- statement:
--   This is the upper hemicontinuity step in the **proof of Proposition 3** (Anti-Commitment) of Luo, *Reputation in the Shadow of Exit* (Appendix, p. 29): "Let $F(\alpha)=\int_Af(a)\,d\alpha(a)$ be the average survival probability of an action profile $\alpha$. Since $N$ is upper hemi-continuous, one has that
--   $$\lim_{\beta\to0}\ \sup_{\alpha\in N(\beta c^*)}|F(\alpha)-\rho|\to0."$$
--   In the construction, $F=\rho$ on $N(0)$. The statement is proved here for an arbitrary continuous $F$ that is constant on $N(0)$.
--
--   Let $G$ be a stage game satisfying the standing assumptions, with nonempty action sets, and let $c^*\neq0$. For $\beta\in[0,1]$, $\beta c^*$ is the lottery that plays $c^*$ with probability $\beta$ and $0$ otherwise. Let $F$ be a real-valued function on mixed short-run profiles that is continuous for the weak topology, and let $\rho\in\mathbb R$ with $F(\alpha)=\rho$ for every static Nash profile $\alpha\in N(0)$. Then for every $\varepsilon>0$ there is $\eta>0$ such that
--   $$|F(\alpha)-\rho|<\varepsilon\qquad\text{for all }\beta\in[0,\eta]\text{ and all }\alpha\in N(\beta c^*).$$
--   That is, $\sup_{\alpha\in N(\beta c^*)}|F(\alpha)-\rho|\to0$ as $\beta\to0$.
--
--   In the proof of Proposition 3 this guarantees that, when the prior puts almost all mass on rationality ($\beta=1-\mu_0(\omega_R)\to0$), the first-period survival probability is close to $\rho$. That is what makes the low-payoff equilibrium's payoff at most about $\rho(\bar v+V_*)$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Proposition 3, p. 29; closed graph of N, Section 2.1, p. 7

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, proof of Proposition 3, p. 29: "Since N is upper hemi-continuous, one has that lim_{β→0} sup_{α∈N(βc*)} |F(α) - ρ| → 0." -/
theorem proposition_3_uhc_near_static {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    [∀ i, Nonempty (A i)]
    (G : StageGame n A Y) (hG : G.Standing) (cstar : G.toEnv.C) (hcs : cstar ≠ G.toEnv.zero)
    (F : MixedProfile A → ℝ) (hF : Continuous F) (ρ : ℝ)
    (hρ : ∀ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), F α = ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ β ∈ Set.Icc (0 : ℝ) η, ∀ α ∈ G.toEnv.resp (G.toEnv.binary β cstar), |F α - ρ| < ε := by sorry

end ReputationExit
