-- Prove2me | Theorems.hex_e1.hex_5a.Thm_CtxBilateralTrade_proposition_4_3
-- name    : CtxBilateralTrade.proposition_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:27.409147+00:00
-- url     : https://prove2.me/theorems/e15a7cce-307d-5eac-9e98-a1407864d947
-- title:
--   Proposition 4.3 — Ω(d) lower bound for two-bit GFT with per-round budget balance
-- statement:
--   There is an absolute $c>0$ such that for every $d\ge1$, every horizon $T\ge d$ and every (possibly randomized) two-bit algorithm that enforces per-round budget balance on every instance and every seed, some instance ($s,b,x_t\in\mathbb B$) has expected GFT regret at least $c\,d$.
--
--   Differences from the source:
--   - reading: regret Ω(d) → ∃ c > 0 before d and T; for every d ≥ 1, T ≥ d and every algorithm of the class there is an instance with E[R_T] ≥ c·d; reason: Ω(·) with an absolute constant, quantified 'for every algorithm there is an instance'; T ≥ d because the instance needs d rounds and with T < d the regret is at most 2T
--   - encoding: rounds t = 1, …, T and an instance (s, b, x_1, …, x_T) → rounds t = 0, …, T−1 and an `Instance d` carrying an infinite context sequence in 𝔹 of which the first T are used; reason: index shift; every finite context sequence extends (e.g. by 0) and only the first T contexts enter the regret, so the instances are the same
--   - encoding: a randomized algorithm and the expectation over its randomness → `RandAlgorithm d F`: a probability space of seeds and, per seed, a deterministic algorithm whose prices are measurable in the seed for each fixed round and history; expectation is the Bochner integral over the seeds; reason: the measurability makes the regret a bounded measurable function of the seed, so the expectation is the genuine one (no junk value for non-integrable maps)
-- source:
--   Cosson, Fusco, Gupta, Leonardi, Paes Leme and Russo, Contextual Online Bilateral Trade, arXiv:2602.12903v1, Proposition 4.3, p. 11 (PDF p. 12); proof p. 26 (PDF p. 27)

import Definitions.hex_e9.hex_ae.Def_CtxBilateralTrade_Model_pricing

namespace CtxBilateralTrade

/-- arXiv:2602.12903v1, Proposition 4.3, p. 11: in the two-bit feedback model every
efficiency-maximizing algorithm (possibly randomized) that enforces per-round budget balance
suffers regret `Ω(d)`: for an absolute `c > 0`, every `d ≥ 1` and horizon `T ≥ d`, some instance
(in the paper's model: `s, b, x_t` in the unit `ℓ₂` ball) has expected regret at least `c · d`. -/
theorem proposition_4_3 :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 1 ≤ d → ∀ T : ℕ, d ≤ T →
      ∀ A : RandAlgorithm d (Bool × Bool),
        (∀ ω (I : Instance d), BudgetBalanced twoBit (A.alg ω) I T) →
          ∃ I : Instance d, c * (d : ℝ) ≤ A.expGftRegret twoBit I T := by sorry

end CtxBilateralTrade
