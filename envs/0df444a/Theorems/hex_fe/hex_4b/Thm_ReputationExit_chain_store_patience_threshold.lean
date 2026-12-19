-- Prove2me | Theorems.hex_fe.hex_4b.Thm_ReputationExit_chain_store_patience_threshold
-- name    : ReputationExit.chain_store_patience_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:10:27.007679+00:00
-- url     : https://prove2.me/theorems/fe4b164c-7778-51a9-a552-60230c3459b4
-- title:
--   Chain-store game: Fight is a Stackelberg action iff $2\varepsilon-(1-\eta)(2-\delta)\le d\,\varepsilon\delta(1-\eta)$
-- statement:
--   An explicit patience threshold for deterrence in the chain-store game with exit (Luo, *Reputation in the Shadow of Exit*, Section 4, p. 18; Appendix B.2, p. 41).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities $\varepsilon$ after entry, $1-\eta$ after (Out, Fight) and $1-\eta/2$ after (Out, Accommodate). Assume $\eta>0$, $1-\eta\ge\frac23$ and $\varepsilon\in(0,1)$. For a discount factor $d\in(0,1)$, let $c^*_d\subseteq\{0,1\}$ be the incumbent's lower Stackelberg actions, with $1$ = Fight and $0$ = Accommodate.
--
--   **Statement.** For every $d\in(0,1)$,
--
--   $$
--   1\in c^*_d\iff 2\varepsilon-(1-\eta)(2-\delta)\le d\,\varepsilon\delta(1-\eta),
--   $$
--
--   $$
--   0\in c^*_d\iff d\,\varepsilon\delta(1-\eta)\le 2\varepsilon-(1-\eta)(2-\delta).
--   $$
--
--   Equivalently, with the patience threshold
--
--   $$
--   d^*=\frac{2\varepsilon-(1-\eta)(2-\delta)}{\varepsilon\delta(1-\eta)},
--   $$
--
--   the incumbent fights exactly when $d\ge d^*$ and accommodates exactly when $d\le d^*$. The right-hand side $d\,\varepsilon\delta(1-\eta)$ grows with patience, so this is the chain-store patience effect in closed form: longer-lived firms care more about deterring entrants. If $2\varepsilon\le(1-\eta)(2-\delta)$, fighting is optimal at every discount factor.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 4, p. 18 (Tables 1-2); Appendix B.2, p. 41 (paragraph after Proposition B.1)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Section 4, p. 18 (Tables 1-2) and Appendix B.2, p. 41 ("longer-lived firms care more about ensuring entrants are deterred"): in the chain-store game, Fight is a lower Stackelberg action at discount factor d iff 2ε - (1-η)(2-δ) ≤ d ε δ (1-η), and Accommodate iff the reverse inequality holds. So Fight is optimal exactly above the patience threshold d* = (2ε - (1-η)(2-δ)) / (ε δ (1-η)). -/
theorem chain_store_patience_threshold (δ ε η d : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : 2 / 3 ≤ 1 - η)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hd : d ∈ Set.Ioo (0 : ℝ) 1) :
    ((1 : ℝ) ∈ (game δ ε η).toEnv.stackelbergSet d ↔
        2 * ε - (1 - η) * (2 - δ) ≤ d * (ε * δ * (1 - η))) ∧
      ((0 : ℝ) ∈ (game δ ε η).toEnv.stackelbergSet d ↔
        d * (ε * δ * (1 - η)) ≤ 2 * ε - (1 - η) * (2 - δ)) := by sorry

end ReputationExit
