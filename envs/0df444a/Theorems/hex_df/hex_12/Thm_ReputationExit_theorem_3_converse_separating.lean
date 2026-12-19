-- Prove2me | Theorems.hex_df.hex_12.Thm_ReputationExit_theorem_3_converse_separating
-- name    : ReputationExit.theorem_3_converse_separating
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:51:04.75227+00:00
-- url     : https://prove2.me/theorems/df12ed67-e0a4-5a53-bc35-24e459750608
-- title:
--   Theorem 3 converse, separating case: $\limsup_{(\delta,\mu_0)\to(1,1)}|\underline U^M-V_*|>0$
-- statement:
--   This is the converse half of **Theorem 3** (discounted Markov commitment) of Luo, *Reputation in the Shadow of Exit*, in the *separating* case. In that case incentive compatibility fails at the bottom of the belief range ($\beta=0$) but holds at the top ($\beta=1$). The statement adds a uniform gap between the static Nash payoff and the Stackelberg payoff.
--
--   Consider the exit game built from a stage game $G$ satisfying the standing assumptions and Assumption 1. For each $\delta\in(0,1)$ let $c^*(\delta)$ be a lower Stackelberg action at $\delta$. Write $\mathrm{pay}(\alpha,c)=\mathbb E_\alpha[f(a,c)v(a,c)]$ and $\mathrm{surv}(\alpha,c)=\mathbb E_\alpha[f(a,c)]$. Let $\varepsilon>0$. Suppose that for discount factors $\delta$ arbitrarily close to $1$:
--
--   1. **IC fails strictly at $\beta=0$:** for every $\alpha\in N(0)$,
--   $$\mathrm{pay}(\alpha,c^*(\delta))+\delta\,\mathrm{surv}(\alpha,c^*(\delta))\,V_*(\delta) < \mathrm{pay}(\alpha,0)+\delta\,\mathrm{surv}(\alpha,0)\,\bar V_0(\delta);$$
--   2. **IC holds at $\beta=1$:** for every $\alpha\in N(c^*(\delta))$,
--   $$\mathrm{pay}(\alpha,0)+\delta\,\mathrm{surv}(\alpha,0)\,\bar V_0(\delta) \le \mathrm{pay}(\alpha,c^*(\delta))+\delta\,\mathrm{surv}(\alpha,c^*(\delta))\,V_*(\delta);$$
--   3. **uniform gap:** $\bar V_0(\delta)+\varepsilon\le V_*(\delta)$.
--
--   Then for $(\delta,\mu_0(\omega_R))$ arbitrarily close to $(1,1)$ (from below in both coordinates), Markov perfect equilibria exist and
--   $$\underline U^M(\delta,\mu_0)\le V_*(\delta)-\varepsilon/2 .$$
--   In particular
--   $$\limsup_{(\delta,\mu_0(\omega_R))\to(1,1)}\big|\underline U^M(\delta)-V_*(\delta)\big|\ \ge\ \varepsilon/2>0,$$
--   which is the converse conclusion of Theorem 3 in this case.
--
--   **Formalization Note** The limit is taken along the product filter `𝓝[<] 1 ×ˢ 𝓝[<] 1` on $(\delta,p)$, where $p=\mu_0(\omega_R)$ is the prior probability of the rational type.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix B.3, Theorem 3 (converse), p. 42, via the first case of the Proof of Theorem 1 (Converse), p. 32; with an added uniform gap hypothesis

import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted

namespace ReputationExit

open Filter Set Topology

/-- Luo, arXiv:2404.18884v8, Theorem 3 (converse, p. 42) in the separating case of the proof of Theorem 1 (converse, p. 32), with a uniform gap `\bar V_0(δ) + ε ≤ V_*(δ)`. -/
theorem theorem_3_converse_separating {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cs : ℝ → G.toEnv.C)
    (hcs : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, G.toEnv.IsLowerStackelbergAction δ (cs δ))
    (ε : ℝ) (hε : 0 < ε)
    (hfreq : ∃ᶠ δ in 𝓝[<] (1 : ℝ),
      (∀ r ∈ G.toEnv.resp (PMF.pure G.toEnv.zero),
        G.toEnv.pay r (cs δ) + δ * (G.toEnv.surv r (cs δ) * G.toEnv.lowerStackelberg δ) <
          G.toEnv.pay r G.toEnv.zero +
            δ * (G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic δ)) ∧
      (∀ r ∈ G.toEnv.resp (PMF.pure (cs δ)),
        G.toEnv.pay r G.toEnv.zero +
            δ * (G.toEnv.surv r G.toEnv.zero * G.toEnv.upperStatic δ) ≤
          G.toEnv.pay r (cs δ) + δ * (G.toEnv.surv r (cs δ) * G.toEnv.lowerStackelberg δ)) ∧
      G.toEnv.upperStatic δ + ε ≤ G.toEnv.lowerStackelberg δ) :
    ∃ᶠ q in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ),
      (G.toEnv.markovPayoffs (cs q.1) q.1 q.2).Nonempty ∧
        G.toEnv.lowerMarkov (cs q.1) q.1 q.2 ≤ G.toEnv.lowerStackelberg q.1 - ε / 2 := by sorry

end ReputationExit
