-- Prove2me | Theorems.hex_dd.hex_a8.Thm_TimePriorityAuction_proposition_4_1
-- name    : TimePriorityAuction.proposition_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:18:39.74211+00:00
-- url     : https://prove2.me/theorems/dda8fa4c-895e-5547-8fb0-6939e6d05292
-- title:
--   Proposition 4.1 — Timeboost lowers total transactions and raises sequencer revenue: K*_tb < K*, R*_tb > R*
-- statement:
--   Proposition 4.1 (arXiv:2512.10094v3, p. 16). Let $N\ge3$, $v>0$, $g\in(0,v)$, $r\in(0,1)$, $\lambda,T>0$, $V=v-(1-r)g$ and linear cost $Ck$ with $C=rg$. The Timeboost latency race has a symmetric equilibrium, and in every symmetric equilibrium $(k_l^*,k_w^*)$ arbitrageurs send fewer total transactions and the sequencer earns more revenue than in the baseline setting: $K_{tb}^*=k_w^*+(N-1)k_l^*<K^*=Nk^*$ and $R_{tb}^*=V-Nu_l^*>R^*=V-Nu_i^*$, where $k^*$ is the baseline equilibrium and $u_i^*$ its payoff.
--
--   Differences from the source:
--   - encoding: K*_tb, R*_tb (Prop. 4.1); printed on p. 15 as K*_A and 'W*_{K*} = N u*_l, R*_{K*} = V − W* = V − N u*_l' → kw + (N − 1)·kl and V − N·raceLoserValue; reason: the notation of p. 15 (subscript typo K* for A); the winner pays u*_w − u*_l, so every arbitrageur ends with u*_l
--   - encoding: R* = V − W* = V − N u*_i (p. 14) → V − N·baselineValue k for the baseline equilibrium k; reason: the paper's definition; its value ((N−1)/N)V is the closed-forms milestone
--   - reading: the claim presupposes the Timeboost equilibrium → existence of a symmetric race equilibrium is stated as a conjunct; reason: the proof's first step (PDF 39-41) establishes it for linear costs
--   - reading: the exponential-race model of Section 4 → the closed-form Timeboost payoffs of the general model with cost C·k; reason: p. 15 shows the exponential race gives exactly these payoffs (milestone 'Section 4 Timeboost continuation payoffs')
--   - reading: T is the time advantage, sign not stated → 0 < T; reason: the proof shows u*_l < V/N² 'for any T > 0' (PDF 40); at T = 0 both sides are equal
--   - encoding: Tullock ratio k_i/(k_i + Σ k_{-i}) undefined when all efforts are 0 → Lean's x/0 = 0 in every payoff ratio; reason: the all-zero profile is never an equilibrium under this convention (a deviation to small k > 0 is profitable), so the equilibria are those of the paper
--   - encoding: symmetric NE (k*_l, k*_w) of the latency race subgame after the auction → IsSymRaceNE: for every winner identity w, 'w plays kw, all others kl' is a pure NE with deviations to any effort ≥ 0; reason: the subgame is symmetric under relabelling, so this is the same equilibrium notion
-- source:
--   arXiv:2512.10094v3, Proposition 4.1, p. 16

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_b2.hex_24.Def_TimePriorityAuction_baselinePayoff
import Definitions.hex_42.hex_74.Def_TimePriorityAuction_racePayoff

set_option autoImplicit false

namespace TimePriorityAuction

/-- **Proposition 4.1** (arXiv:2512.10094v3, p. 16). In the blockchain setting
(`V = v − (1 − r) g`, linear cost `C k` with `C = r g`), the Timeboost latency race has a symmetric
equilibrium, and in every such equilibrium arbitrageurs send fewer total transactions,
`K*_tb = k*_w + (N − 1) k*_l < K* = N k*`, and the sequencer earns more revenue,
`R*_tb = V − N u*_l > R* = V − N u*_i`, than in the baseline setting.
Atoms: (fewer-tx, with existence) and (more-revenue). -/
theorem proposition_4_1 (N : ℕ) (hN : 3 ≤ N) (v g r lam T : ℝ) (hv : 0 < v) (hg0 : 0 < g)
    (hgv : g < v) (hr0 : 0 < r) (hr1 : r < 1) (hlam : 0 < lam) (hT : 0 < T) :
    let V := v - (1 - r) * g
    let C := r * g
    (∃ kl kw : ℝ, IsSymRaceNE N V lam T (fun x => C * x) kl kw) ∧
    ∀ k : ℝ, IsSymBaselineNE N V (fun x => C * x) k →
      ∀ kl kw : ℝ, IsSymRaceNE N V lam T (fun x => C * x) kl kw →
        kw + ((N : ℝ) - 1) * kl < (N : ℝ) * k ∧
        V - (N : ℝ) * baselineValue N V (fun x => C * x) k <
          V - (N : ℝ) * raceLoserValue N V lam T (fun x => C * x) kl kw := by sorry

end TimePriorityAuction
