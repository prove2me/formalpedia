-- Prove2me | Theorems.hex_e4.hex_e5.Thm_ReputationExit_proposition_3_pos
-- name    : ReputationExit.proposition_3_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:27:38.537715+00:00
-- url     : https://prove2.me/theorems/e4e5a657-edfa-5104-a45c-2df8016ead2c
-- title:
--   Proposition 3 (Anti-Commitment) for countable $C$ when $v(\cdot,\hat c)>0$ on the supports of $N(\hat c)$
-- statement:
--   This is Proposition 3 (Anti-Commitment) of the source for a countable set $C$ of long-run actions, under one extra positivity hypothesis.
--
--   Fix primitives $(C,u,v,\rho)$ satisfying the standing assumptions such that:
--
--   1. $\{0\}=\arg\max_{c\in C}v(a,c)$ for every pure short-run profile $a$;
--   2. for some $\hat c\in C$, the closures of $\bigcup_{\alpha\in N(0)}\operatorname{supp}\alpha$ and $\bigcup_{\alpha\in N(\hat c)}\operatorname{supp}\alpha$ are disjoint, and $\inf_{\alpha\in N(\hat c)}\mathbb E_\alpha v(\cdot,\hat c)>0$;
--   3. $v(a,\hat c)>0$ for every $a$ in the closure of $\bigcup_{\alpha\in N(\hat c)}\operatorname{supp}\alpha$.
--
--   Then for all $M,\varepsilon>0$ there exist $\xi>0$, a survival function $f$ and a lower Stackelberg action $c^*$ with the following properties:
--
--   - $f$ is continuous with values in $(0,1-\xi]$, Assumption 1 holds, and $c^*$ is strictly incentive compatible;
--   - for every prior $p=\mu_0(\omega_R)\in(0,1)$, sequential equilibria exist and
--   $$\overline U\ \ge\ V_*\ \ge\ M;$$
--   - the worst sequential-equilibrium payoff becomes small as the prior on the rational type tends to one:
--   $$\limsup_{\mu_0(\omega_R)\to1}\underline U\ \le\ \varepsilon .$$
--
--   **Formalization Note** Hypothesis 3 is not in the source. It replaces the source's standing assumption that a lower Stackelberg action exists (footnote 11, p. 9), which is not automatic when $C$ is infinite. With one short-run player it follows from hypothesis 2.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 3 (Anti-Commitment), pp. 12-13; proof in the Appendix, pp. 28-29; footnote 11 p. 9 (existence of a Stackelberg action)

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

namespace ReputationExit

open Filter Set Topology

theorem proposition_3_pos {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hUV : G.StandingUV) (hρ : ∀ a, ∀ c ∈ G.C, ∑ y, G.ρ a c y = 1)
    (hdom : ∀ a, {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} = {0})
    (chat : G.toEnv.C)
    (hsep : closure (⋃ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), (profileMeasure α).support) ∩
      closure (⋃ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support) = ∅)
    (hpos : 0 < sInf ((fun α => StageGame.expect α (fun a => G.v a chat)) ''
      G.toEnv.resp (PMF.pure chat)))
    (hvpos : ∀ a ∈ closure (⋃ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support),
      0 < G.v a chat) :
    ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ f' : (∀ i, A i) → ℝ → ℝ, ∃ cstar : G.toEnv.C,
        let G' : StageGame n A Y := { G with f := f' }
        G'.StandingF ξ ∧ G'.Assumption1 ∧
        G'.toEnv.IsLowerStackelbergAction 1 cstar ∧ G'.toEnv.StrictIC 1 cstar ∧
        -- (1) \bar U ≥ V_* ≥ M
        (∀ p ∈ Set.Ioo (0 : ℝ) 1, (G'.toEnv.seqPayoffs cstar 1 p).Nonempty ∧
          G'.toEnv.lowerStackelberg 1 ≤ G'.toEnv.upperSeq cstar 1 p) ∧
        M ≤ G'.toEnv.lowerStackelberg 1 ∧
        -- (2) limsup_{μ₀(ω_R) → 1} \underline U ≤ ε
        ∀ ε' > ε, ∀ᶠ p in 𝓝[<] (1 : ℝ),
          (G'.toEnv.seqPayoffs cstar 1 p).Nonempty ∧ G'.toEnv.lowerSeq cstar 1 p < ε' := by sorry

end ReputationExit
