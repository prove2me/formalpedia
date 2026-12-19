-- Prove2me | Theorems.hex_e9.hex_cc.Thm_ReputationExit_chain_store_complete_info_markov
-- name    : ReputationExit.chain_store_complete_info_markov
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:34:35.02924+00:00
-- url     : https://prove2.me/theorems/e9cc0b29-5a6c-5ed1-aac3-32987a324df3
-- title:
--   Chain-store game, complete information: lowest and highest Markov payoffs equal $V_0(d)=\frac{2\varepsilon}{1-d\varepsilon}$
-- statement:
--   Without reputational concerns, the Markov refinement holds the chain-store incumbent down to the payoff of always accommodating (Luo, *Reputation in the Shadow of Exit*, Proposition 2, p. 12, and its discounted version in Supplemental Appendix B.3, applied to the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon,\eta\in(0,1)$. The incumbent's stage actions are $0$ (Accommodate) and $1$ (Fight). Fix a discount factor $d\in(0,1]$ and any commitment action $c^*\in\{0,1\}$. Consider the game in which the prior puts probability $1$ on the rational type, $\mu_0(\omega_R)=1$. Write $\mathcal U^M(d)$ for the set of the incumbent's Markov equilibrium payoffs, with infimum $\underline U^M(d)$ and supremum $\overline U^M(d)$.
--
--   **Statement.** $\mathcal U^M(d)\neq\emptyset$, and
--
--   $$
--   \underline U^M(d)=\overline U^M(d)=\frac{2\varepsilon}{1-d\varepsilon}.
--   $$
--
--   The right-hand side is $V_0(d)$, the incumbent's value from accommodating in every period: the stage payoff $2$ is earned while the incumbent survives, which happens with probability $\varepsilon$ per period. This is the chain-store case of Proposition 2: under complete information, Markov strategies cannot condition on anything that changes along the path, so the incumbent cannot be rewarded for fighting. Its payoff is therefore pinned at the static value $V_0(d)$, well below the Stackelberg payoff $V^*(d)$ that reputation secures in Theorems 1 and 3.
--
--   **Formalization Note.** `lowerMarkov` and `upperMarkov` at prior $1$ are the infimum and supremum of the Markov equilibrium payoff set of the platform model.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 2, p. 12; Supplemental Appendix B.3 (fixed discount factor); Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Proposition 2, p. 12 (at a fixed discount factor, Appendix B.3), applied to the chain-store game of Section 4 (Tables 1-2, p. 18): with complete information (prior weight 1 on the rational type), Markov equilibria exist and the lower and upper Markov payoffs of the incumbent both equal the static payoff V_0(d) = 2ε/(1 - dε) of always accommodating, for every discount factor d ∈ (0,1] and every commitment action. -/
theorem chain_store_complete_info_markov (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (cstar : (game δ ε η).toEnv.C) :
    ((game δ ε η).toEnv.markovPayoffs cstar d 1).Nonempty ∧
      (game δ ε η).toEnv.lowerMarkov cstar d 1 = 2 * ε / (1 - d * ε) ∧
      (game δ ε η).toEnv.upperMarkov cstar d 1 = 2 * ε / (1 - d * ε) := by sorry

end ReputationExit
