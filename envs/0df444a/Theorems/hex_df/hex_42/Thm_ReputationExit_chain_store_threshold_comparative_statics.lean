-- Prove2me | Theorems.hex_df.hex_42.Thm_ReputationExit_chain_store_threshold_comparative_statics
-- name    : ReputationExit.chain_store_threshold_comparative_statics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:58:45.25504+00:00
-- url     : https://prove2.me/theorems/df42f1c3-7234-5e50-ab78-2acc056a2a3f
-- title:
--   Chain store: $K$, $\varepsilon_s$ and $\bar\varepsilon$ fall in $\delta$ and $\eta$, so Fight-IC survives lowering $\delta$ or $\eta$
-- statement:
--   The thresholds of Proposition 4 move monotonically with the two remaining parameters of the chain store. A smaller cost of fighting against an entrant who stays out, or a smaller exit risk after staying out, makes deterrence easier, and Fight-incentive compatibility survives such a change (Luo, *Reputation in the Shadow of Exit*, Proposition 4, p. 18, and its proof, pp. 34-35; observations on p. 19).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, where the incumbent earns $2-\delta$ from fighting when the entrant stays out. Table 2 gives survival probabilities with $\varepsilon\in(0,1)$ after entry and $1-\eta$ (Fight) or $1-\frac\eta2$ (Accommodate) after staying out, with $\eta>0$ and $1-\eta\ge\frac23$, that is $\eta\in(0,\frac13]$. Proposition 4 defines
--   $$
--   K(\delta,\eta)=\frac{(1-\eta)(2-\delta)}{\eta},\qquad \varepsilon_s(\delta,\eta)=\frac{K}{K+2},\qquad \bar\varepsilon(\delta,\eta)=1-\frac2K .
--   $$
--
--   **Statement.** Fix $\delta\in(0,1)$ and $\eta\in(0,\frac13]$.
--
--   1. $K$, $\varepsilon_s$ and $\bar\varepsilon$ are strictly decreasing in $\delta$ on $(0,1)$ (with $\eta$ fixed).
--   2. $K$, $\varepsilon_s$ and $\bar\varepsilon$ are strictly decreasing in $\eta$ on $(0,\frac13]$ (with $\delta$ fixed).
--   3. Let $\varepsilon>0$, $\delta'\in(0,1)$ and $\eta'>0$ with $\delta'\le\delta$ and $\eta'\le\eta$, and suppose $\varepsilon<\varepsilon_s(\delta,\eta)$. Then $\varepsilon<\varepsilon_s(\delta',\eta')$. Moreover, if Fight satisfies strict (resp. weak) Fight-incentive compatibility in the undiscounted game with parameters $(\delta,\varepsilon,\eta)$, then it does so in the game with parameters $(\delta',\varepsilon,\eta')$.
--
--   The first observation after Proposition 4 singles out the survival probability $\varepsilon$ after entry as the key parameter. This result complements it for the other two parameters: lowering $\delta$ or $\eta$ raises the value $K$ of always fighting, so the region $(0,\bar\varepsilon)$ where commitment payoffs are selected in Markov equilibrium (Proposition 4(1)) only grows.
--
--   **Formalization Note.** `StrictIC 1 (fight δ ε η)` and `WeakIC 1 (fight δ ε η)` are strict and weak $c^*$-incentive compatibility (Definition 2, p. 10) at discount factor $1$, with commitment action Fight. The constraint $1-\eta\ge\frac23$ is written as $\eta\in(0,\frac13]$ in items 1 and 2.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 4, p. 18 (K, epsilon_s, epsilon-bar; Tables 1-2); proof of Proposition 4, pp. 34-35; observations after Proposition 4, p. 19; Definition 2, p. 10

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Proposition 4 (p. 18) and its proof (pp. 34-35), with the observations on p. 19, for the chain-store game of Section 4 (Tables 1-2, p. 18): the constants K = (1-η)(2-δ)/η, ε_s = K/(K+2) and ε̄ = 1 - 2/K are strictly decreasing in the payoff parameter δ ∈ (0,1) and in the exit parameter η ∈ (0,1/3]; hence lowering δ or η preserves ε < ε_s and preserves strict and weak Fight-incentive compatibility. -/
theorem chain_store_threshold_comparative_statics (δ η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : (2 : ℝ) / 3 ≤ 1 - η) :
    StrictAntiOn (fun x : ℝ => K x η) (Set.Ioo 0 1) ∧
    StrictAntiOn (fun y : ℝ => K δ y) (Set.Ioc 0 (1 / 3)) ∧
    StrictAntiOn (fun x : ℝ => epsilonS x η) (Set.Ioo 0 1) ∧
    StrictAntiOn (fun y : ℝ => epsilonS δ y) (Set.Ioc 0 (1 / 3)) ∧
    StrictAntiOn (fun x : ℝ => epsilonBar x η) (Set.Ioo 0 1) ∧
    StrictAntiOn (fun y : ℝ => epsilonBar δ y) (Set.Ioc 0 (1 / 3)) ∧
    ∀ (ε δ' η' : ℝ), 0 < ε → δ' ∈ Set.Ioo (0 : ℝ) 1 → 0 < η' → δ' ≤ δ → η' ≤ η →
      ε < epsilonS δ η →
      ε < epsilonS δ' η' ∧
      ((game δ ε η).toEnv.StrictIC 1 (fight δ ε η) →
        (game δ' ε η').toEnv.StrictIC 1 (fight δ' ε η')) ∧
      ((game δ ε η).toEnv.WeakIC 1 (fight δ ε η) →
        (game δ' ε η').toEnv.WeakIC 1 (fight δ' ε η')) := by sorry

end ReputationExit
