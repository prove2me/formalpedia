-- Prove2me | Theorems.hex_fc.hex_d4.Thm_ReputationExit_payoff_bound_low_survival
-- name    : ReputationExit.payoff_bound_low_survival
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:54:03.563701+00:00
-- url     : https://prove2.me/theorems/fcd4272a-9522-5111-aa78-8ad2b20b5ad8
-- title:
--   Low survival caps every payoff stream at $p/(1-p)$
-- statement:
--   Let $E$ be a reduced reputation environment (Section 2) with long-run action set $C$, short-run Nash correspondence $N(\cdot)$, finite public-signal space $Y$, survival-weighted signal probabilities $f(\alpha,c)\rho(y\mid\alpha,c)\ge0$, and survival-weighted stage payoffs $f(\alpha,c)v(\alpha,c)$. Fix a discount factor $\delta\in[0,1]$ and constants $0\le s<1$, $B\ge0$. Suppose every short-run profile $\alpha$ that is a Nash reply to some long-run mixed action $\gamma$, i.e. $\alpha\in N(\gamma)$, satisfies, for every action $c\in C$:
--
--   1. the per-period survival probability is small: $\sum_{y}f(\alpha,c)\rho(y\mid\alpha,c)\le s$;
--   2. the stage payoff is small: $|f(\alpha,c)v(\alpha,c)|\le sB$.
--
--   Then for every long-run strategy and every short-run strategy that plays Nash replies at each history, the continuation payoff from any history satisfies
--
--   $$
--   \Bigl|\ \mathbb E\sum_{t\ge0}\delta^t v(a_t,c_t)\prod_{s'\le t}f(a_{s'},c_{s'})\ \Bigr|\ \le\ \frac{sB}{1-s}.
--   $$
--
--   Consequently $\bar U,\ \underline U,\ \bar U^M,\ \underline U^M\le \dfrac{sB}{1-s}$ for every commitment action $c^*$ and prior.
--
--   This is the final step of the proof of Theorem 2(2) (p. 37 of the source): once the per-period survival probability is at most $p\le\tau/\eta^2$, every payoff stream is bounded by $p/(1-p)$, which vanishes as $\tau\to0$.
--
--   **Formalization Note** The extrema $\bar U,\underline U,\bar U^M,\underline U^M$ are `sSup`/`sInf` of the payoff sets; an empty set has extremum $0$, which also satisfies the bound.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Theorem 2(2), p. 37 ("any per-period survival probability is bounded by τ/η², and so any payoff stream is bounded by p/(1−p) with p ≤ τ/η²")

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false

namespace ReputationExit

open Set

theorem payoff_bound_low_survival {R Y : Type*} [Fintype Y] (E : Env R Y) {δ s B : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hs0 : 0 ≤ s) (hs1 : s < 1) (hB : 0 ≤ B)
    (hsurv : ∀ γ, ∀ r ∈ E.resp γ, ∀ c y, 0 ≤ E.survSig r c y)
    (hsum : ∀ γ, ∀ r ∈ E.resp γ, ∀ c, ∑ y, E.survSig r c y ≤ s)
    (hpay : ∀ γ, ∀ r ∈ E.resp γ, ∀ c, |E.pay r c| ≤ s * B) :
    (∀ (τ : E.History → PMF E.C) (σS : E.History → R), (∀ h, ∃ γ, σS h ∈ E.resp γ) →
        ∀ h : E.History, |E.contValue δ τ σS h| ≤ s * B / (1 - s)) ∧
    ∀ (cstar : E.C) (p : ℝ),
      E.upperSeq cstar δ p ≤ s * B / (1 - s) ∧ E.lowerSeq cstar δ p ≤ s * B / (1 - s) ∧
      E.upperMarkov cstar δ p ≤ s * B / (1 - s) ∧ E.lowerMarkov cstar δ p ≤ s * B / (1 - s) := by sorry
