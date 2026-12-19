-- Prove2me | Theorems.hex_e6.hex_4b.Thm_ReputationExit_chain_store_normalized_payoffs_vanish
-- name    : ReputationExit.chain_store_normalized_payoffs_vanish
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:24:45.00421+00:00
-- url     : https://prove2.me/theorems/e64b073a-9962-5928-b81f-ec93411e6264
-- title:
--   Chain-store game: normalized payoffs $(1-d)V_*(d),(1-d)V^0(d)\to0$ while $V_*(d)-V^0(d)\to K-\frac{2\varepsilon}{1-\varepsilon}>0$
-- statement:
--   Why the paper works with undiscounted payoffs: in the chain-store game, normalized discounted payoffs vanish in the patient limit even though the payoffs they normalize remain far apart (Luo, *Reputation in the Shadow of Exit*, Supplemental Appendix B.1, pp. 38–39).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\eta>0$, $1-\eta\ge\frac23$, and $0<\varepsilon<\varepsilon_s=\frac K{K+2}$, where $K=\frac{(1-\eta)(2-\delta)}\eta$. At discount factor $d$:
--
--   - $V_*(d)$ is the incumbent's lower Stackelberg payoff;
--   - $V^0(d)$ is the lower static payoff, the value of accommodating forever against entry.
--
--   **Statement.** As $d\to1^-$:
--
--   1. $(1-d)\,V_*(d)\to0$;
--   2. $(1-d)\,V^0(d)\to0$;
--   3. $V_*(d)-V^0(d)\to K-\frac{2\varepsilon}{1-\varepsilon}$, and this limit is strictly positive.
--
--   Lemma B.1 shows that, whenever exit has positive probability bounded away from zero, discounted *average* payoffs $(1-d)\sum_t d^t v_t\prod_s f_s$ vanish as $d\to1$. The paper concludes that "it is not fruitful to compare discounted average payoffs in the patient limit, as they will often be zero even when payoffs are meaningfully different", and therefore works with the undiscounted payoffs $V$. This result exhibits the phenomenon in the paper's own example. Both normalized payoffs collapse to $0$, while the reputation premium of committing to Fight over accommodating converges to the positive number $K-\frac{2\varepsilon}{1-\varepsilon}$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.1, pp. 38-39 (Lemma B.1 and the following remark); Section 4, p. 18 (Tables 1-2, Proposition 4)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
set_option autoImplicit false

namespace ReputationExit

open Filter Topology ChainStore

/-- Luo, arXiv:2404.18884v8, Supplemental Appendix B.1, pp. 38-39 (Lemma B.1 and the remark "it is not fruitful to compare discounted average payoffs in the patient limit, as they will often be zero even when payoffs are meaningfully different"), illustrated in the chain-store game: for ε ∈ (0, ε_s) the normalized Stackelberg and static payoffs (1-d)V*(d), (1-d)V⁰(d) tend to 0 as d → 1, while the unnormalized difference V*(d) - V⁰(d) tends to K - 2ε/(1-ε) > 0. -/
theorem chain_store_normalized_payoffs_vanish (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : 2 / 3 ≤ 1 - η)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (epsilonS δ η)) :
    Tendsto (fun d => (1 - d) * (game δ ε η).toEnv.lowerStackelberg d) (𝓝[<] 1) (𝓝 0) ∧
    Tendsto (fun d => (1 - d) * (game δ ε η).toEnv.lowerStatic d) (𝓝[<] 1) (𝓝 0) ∧
    Tendsto (fun d => (game δ ε η).toEnv.lowerStackelberg d - (game δ ε η).toEnv.lowerStatic d)
      (𝓝[<] 1) (𝓝 (K δ η - 2 * ε / (1 - ε))) ∧
    0 < K δ η - 2 * ε / (1 - ε) := by sorry

end ReputationExit
