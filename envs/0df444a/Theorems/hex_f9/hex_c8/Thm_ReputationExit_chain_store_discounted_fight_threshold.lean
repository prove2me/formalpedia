-- Prove2me | Theorems.hex_f9.hex_c8.Thm_ReputationExit_chain_store_discounted_fight_threshold
-- name    : ReputationExit.chain_store_discounted_fight_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:07:07.578079+00:00
-- url     : https://prove2.me/theorems/f9c8ad44-2122-516e-9a42-ff9a64587b10
-- title:
--   Chain-store game: discounted Stackelberg actions, and Fight is uniquely optimal for patient incumbents
-- statement:
--   The discounted Stackelberg actions of the chain-store game with exit (Luo, *Reputation in the Shadow of Exit*, Section 4, p. 18; Appendix B.2, pp. 39–41).
--
--   **Setting.** This is the chain-store game of Section 4 with Table 1 payoffs (parameter $\delta\in(0,1)$) and Table 2 survival probabilities $\varepsilon$, $1-\eta$, $1-\eta/2$. Assume $\eta>0$, $1-\eta\ge\frac23$ and $0<\varepsilon<\varepsilon_s=\frac{K}{K+2}$, where $K=\frac{(1-\eta)(2-\delta)}{\eta}$ (Proposition 4). For a discount factor $d\in(0,1)$, let $c^*_d\subseteq\{0,1\}$ be the incumbent's set of lower Stackelberg actions, i.e. the maximizers of $\min_{a\in N(c)} f(a,c)v(a,c)/(1-d f(a,c))$. Here $1$ is Fight and $0$ is Accommodate.
--
--   **Statement.**
--
--   1. For every $d\in(0,1)$,
--   $$
--   1\in c^*_d\iff\frac{2\varepsilon}{1-d\varepsilon}\le\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)},\qquad 0\in c^*_d\iff\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)}\le\frac{2\varepsilon}{1-d\varepsilon}.
--   $$
--   2. There is $\bar d\in(0,1)$ such that $c^*_d=\{1\}$ for every $d\in[\bar d,1)$.
--
--   The two sides are the discounted values of committing to an action. Committing to Fight deters entry, so the incumbent earns $(1-\eta)(2-\delta)$ per period and survives with probability $1-\eta$. Committing to Accommodate invites entry, so it earns $2\varepsilon$ and survives with probability $\varepsilon$. At $d=1$ the comparison becomes $2\varepsilon/(1-\varepsilon)<K$, which is exactly $\varepsilon<\varepsilon_s$. So Fight, the commitment action of Proposition 4, is the unique Stackelberg action of every sufficiently patient incumbent.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 4, p. 18 (Tables 1-2, Proposition 4); Appendix B.2, pp. 39-41 (discounted lower Stackelberg actions)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Section 4, p. 18 (Tables 1-2, Proposition 4: "F is the commitment action") and Appendix B.2, pp. 39-41 (discounted Stackelberg actions): in the chain-store game with ε ∈ (0, ε_s), fighting is a lower Stackelberg action at discount factor d iff 2ε/(1-dε) ≤ (1-η)(2-δ)/(1-d(1-η)), accommodating iff the reverse inequality holds, and fighting is the unique lower Stackelberg action for all d close to 1. -/
theorem chain_store_discounted_fight_threshold (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : 2 / 3 ≤ 1 - η)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (epsilonS δ η)) :
    (∀ d ∈ Set.Ioo (0 : ℝ) 1,
      ((1 : ℝ) ∈ (game δ ε η).toEnv.stackelbergSet d ↔
        2 * ε / (1 - d * ε) ≤ (1 - η) * (2 - δ) / (1 - d * (1 - η))) ∧
      ((0 : ℝ) ∈ (game δ ε η).toEnv.stackelbergSet d ↔
        (1 - η) * (2 - δ) / (1 - d * (1 - η)) ≤ 2 * ε / (1 - d * ε))) ∧
    ∃ dbar ∈ Set.Ioo (0 : ℝ) 1, ∀ d ∈ Set.Ico dbar 1,
      (game δ ε η).toEnv.stackelbergSet d = {1} := by sorry

end ReputationExit
