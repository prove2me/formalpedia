-- Prove2me | Theorems.hex_eb.hex_13.Thm_ReputationExit_lemma_3_commitment_continuation_value
-- name    : ReputationExit.lemma_3_commitment_continuation_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:15:44.501285+00:00
-- url     : https://prove2.me/theorems/eb130f0a-606b-57b1-9383-235843df8516
-- title:
--   Lemma 3 proof: near-commitment beliefs along $c^*$-paths secure $V_*-\varepsilon$
-- statement:
--   This is the value estimate in the **proof of Lemma 3** of Luo, *Reputation in the Shadow of Exit* (Appendix, p. 31): "$V(h^{t_n}\mid\sigma)\ge V(c^*,h^{t_n})\ge V_*(\eta)$, where $V(c^*,h^t)$ is the long-run player's continuation from simply always taking $c^*$ in the future … since the unconditional strategy at every clean history is of the form $\beta c^*$ and … $\beta_t\ge1-\eta$, so every stage-game pair lies in $N_\eta$." The proof uses it again on p. 31: "after $T$, the long-run player attains at least $V_*(\eta)$ when they play $c^*$ forevermore."
--
--   Let $G$ be a stage game satisfying the standing assumptions and Assumption 1. Consider the game with types $\{\omega_R,\omega_{c^*}\}$, where $c^*\neq0$ and the prior probability $p$ of the rational type is positive. Let $(\sigma,\mu)$ be a Markov perfect equilibrium without discounting. Write:
--
--   - $\mu(h)$ for the belief at history $h$ that the long-run player is rational;
--   - $a(h)=\sigma_L(h)(0)$ for the probability that the rational type plays $0$;
--   - $V(h\mid\sigma)$ for the rational type's equilibrium continuation value at $h$.
--
--   Let $\varepsilon,\eta\in\mathbb R$, and suppose that $\eta$ is chosen so that $V_*(\eta)\ge V_*-\varepsilon$: every $\beta\in[1-\eta,1]$ and every $\alpha\in N(\beta c^*)$ satisfy
--   $$\frac{f(\alpha,c^*)v(\alpha,c^*)}{1-f(\alpha,c^*)}\ \ge\ V_*-\varepsilon .$$
--   Let $h$ be a history such that along every continuation $h\,k$ in which only $c^*$ is played, the short-run players expect $0$ with probability below $\eta$:
--   $$\mu(hk)\,a(hk)<\eta .$$
--   Then
--   $$V(h\mid\sigma)\ \ge\ V_*-\varepsilon .$$
--
--   The bound comes from the deviation "play $c^*$ forever from $h$", which is worth at least $V_*-\varepsilon$ because every stage along it is played against some $\alpha\in N(\beta c^*)$ with $\beta\ge1-\eta$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, Proof of Lemma 3, pp. 30-32

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, proof of Lemma 3, p. 31: "V(h|σ) ≥ V(c*,h) ≥ V_*(η)". -/
theorem lemma_3_commitment_continuation_value {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (hcs : cstar ≠ G.toEnv.zero) (p : ℝ) (hp : 0 < p) (σ : G.toEnv.Strategy)
    (μ : G.toEnv.History → ℝ) (hm : G.toEnv.IsMarkovPerfect cstar 1 p σ μ) (ε η : ℝ)
    (hnear : ∀ β ∈ Set.Icc (0 : ℝ) 1, 1 - η ≤ β → ∀ r ∈ G.toEnv.resp (G.toEnv.binary β cstar),
      G.toEnv.lowerStackelberg 1 - ε ≤ G.toEnv.repeatedValue 1 r cstar)
    (h : G.toEnv.History)
    (hgood : ∀ k : G.toEnv.History, (∀ x ∈ k, x.2 = cstar) →
      μ (h ++ k) * (σ.long (h ++ k) G.toEnv.zero).toReal < η) :
    G.toEnv.lowerStackelberg 1 - ε ≤ G.toEnv.contValue 1 σ.long σ.short h := by sorry

end ReputationExit
