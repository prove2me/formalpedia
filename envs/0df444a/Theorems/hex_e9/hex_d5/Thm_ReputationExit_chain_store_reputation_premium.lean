-- Prove2me | Theorems.hex_e9.hex_d5.Thm_ReputationExit_chain_store_reputation_premium
-- name    : ReputationExit.chain_store_reputation_premium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:43:08.595748+00:00
-- url     : https://prove2.me/theorems/e9d5ce44-10d4-51a2-b9ec-fc864f3b1985
-- title:
--   Chain-store game: the reputation premium $V^*-V^0=K-\frac{2\varepsilon}{1-\varepsilon}$ is positive and decreasing in $\varepsilon$
-- statement:
--   The value of reputation in the chain-store game, and how it depends on the survival probability after entry (Luo, *Reputation in the Shadow of Exit*, Section 4, pp. 18–19).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities. The incumbent survives with probability $\varepsilon$ after entry, $1-\eta$ after Fight without entry, and $1-\eta/2$ after Accommodate without entry. Assume $\eta>0$ and $1-\eta\ge\frac23$, and set
--
--   $$
--   K=\frac{(1-\eta)(2-\delta)}{\eta},\qquad \varepsilon_s=\frac{K}{K+2}.
--   $$
--
--   For the undiscounted game, i.e. discount factor $1$ with exit as the only source of discounting, define:
--
--   - $V^*(\varepsilon)$, the incumbent's lower Stackelberg payoff;
--   - $V^0(\varepsilon)$, the lower static Nash payoff, i.e. the worst Nash value when the incumbent plays the myopic action Accommodate.
--
--   The **reputation premium** is $V^*(\varepsilon)-V^0(\varepsilon)$.
--
--   **Statement.**
--
--   1. For every $\varepsilon\in(0,\varepsilon_s)$,
--   $$
--   V^*(\varepsilon)-V^0(\varepsilon)=K-\frac{2\varepsilon}{1-\varepsilon}>0 .
--   $$
--   2. The premium is strictly decreasing in $\varepsilon$ on $(0,\varepsilon_s)$.
--   3. The premium tends to $K$ as $\varepsilon\to0^+$.
--
--   This makes precise the first observation after Proposition 4. The survival probability $\varepsilon$ after entry acts as an effective discount factor on the Nash path. Lowering it makes the static Nash outcome (entry and accommodation) more costly, since that outcome is worth only $2\varepsilon/(1-\varepsilon)$. Meanwhile the Stackelberg value $K$ of committing to Fight is unchanged. So reputation formation becomes more attractive the more dangerous entry is.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 4, p. 18 (Tables 1-2, Proposition 4) and p. 19 (first observation after Proposition 4)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
set_option autoImplicit false

namespace ReputationExit

open ChainStore Filter Topology

/-- Luo, arXiv:2404.18884v8, Section 4, pp. 18-19 (Proposition 4 and the first observation after it: "lowering ε increases the cost of Nash equilibrium and makes reputation formation more attractive"): in the undiscounted chain-store game with ε ∈ (0, ε_s), the reputation premium V* - V⁰ of the lower Stackelberg payoff over the lower static Nash payoff equals K - 2ε/(1-ε), is positive, is strictly decreasing in ε, and tends to K as ε → 0⁺. -/
theorem chain_store_reputation_premium (δ η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : 2 / 3 ≤ 1 - η) :
    (∀ ε ∈ Set.Ioo (0 : ℝ) (epsilonS δ η),
      (game δ ε η).toEnv.lowerStackelberg 1 - (game δ ε η).toEnv.lowerStatic 1 =
        K δ η - 2 * ε / (1 - ε) ∧
      0 < (game δ ε η).toEnv.lowerStackelberg 1 - (game δ ε η).toEnv.lowerStatic 1) ∧
    StrictAntiOn (fun ε => (game δ ε η).toEnv.lowerStackelberg 1 - (game δ ε η).toEnv.lowerStatic 1)
      (Set.Ioo (0 : ℝ) (epsilonS δ η)) ∧
    Tendsto (fun ε => (game δ ε η).toEnv.lowerStackelberg 1 - (game δ ε η).toEnv.lowerStatic 1)
      (𝓝[>] 0) (𝓝 (K δ η)) := by sorry

end ReputationExit
