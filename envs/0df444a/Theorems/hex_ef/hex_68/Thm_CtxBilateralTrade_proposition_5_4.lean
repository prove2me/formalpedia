-- Prove2me | Theorems.hex_ef.hex_68.Thm_CtxBilateralTrade_proposition_5_4
-- name    : CtxBilateralTrade.proposition_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:21.487847+00:00
-- url     : https://prove2.me/theorems/ef68f912-2a7f-5cc5-a94e-21cd35594488
-- title:
--   Proposition 5.4 — Ω(d log log(T/d)) lower bound for two-bit profit maximization
-- statement:
--   There are absolute constants $c>0$ and $\kappa\ge3$ such that for every $d\ge1$, every horizon $T\ge\kappa d$ and every (possibly randomized) two-bit algorithm whose profit regret is integrable on every instance, some instance ($s,b,x_t\in\mathbb B$) has expected profit regret at least $c\,d\log\log(T/d)$.
--
--   Differences from the source:
--   - reading: regret Ω(d log log T/d) → ∃ c > 0 and κ ≥ 3 before d and T; for every d ≥ 1, T ≥ κ d and every algorithm there is an instance with E[R_T] ≥ c·d·log log(T/d); reason: Ω(·) with absolute constants; 'log log T/d' read as log log(T/d) (the proof's chunks of T/d rounds); the threshold κ ≥ 3 makes log log(T/d) positive
--   - encoding: rounds t = 1, …, T and an instance (s, b, x_1, …, x_T) → rounds t = 0, …, T−1 and an `Instance d` carrying an infinite context sequence in 𝔹 of which the first T are used; reason: index shift; every finite context sequence extends (e.g. by 0) and only the first T contexts enter the regret, so the instances are the same
--   - encoding: a randomized algorithm and the expectation over its randomness → `RandAlgorithm d F`: a probability space of measurable seeds and, per seed, a deterministic algorithm, together with integrability of profit regret on every instance; expectation is the Bochner integral over the seeds; reason: the source's expected regret presupposes that the expectation exists; without integrability Mathlib's real integral returns 0, and profit regret need not be bounded for arbitrary posted prices
-- source:
--   Cosson, Fusco, Gupta, Leonardi, Paes Leme and Russo, Contextual Online Bilateral Trade, arXiv:2602.12903v1, Proposition 5.4, p. 17 (PDF p. 18); proof p. 29 (PDF p. 30)

import Definitions.hex_e9.hex_ae.Def_CtxBilateralTrade_Model_pricing

namespace CtxBilateralTrade

/-- arXiv:2602.12903v1, Proposition 5.4, p. 17: in the two-bit feedback model every
profit-maximizing algorithm (possibly randomized) suffers regret `Ω(d log log (T/d))`: there are
absolute `c > 0` and `κ ≥ 3` such that for every `d ≥ 1` and `T ≥ κ d` some instance (in the
paper's unit-`ℓ₂`-ball model) has expected profit regret at least `c · d · log log (T/d)`.
The randomized algorithm is required to have integrable regret on every instance, making the
source's expectation a genuine real-valued expectation. -/
theorem proposition_5_4 :
    ∃ c : ℝ, 0 < c ∧ ∃ κ : ℝ, 3 ≤ κ ∧ ∀ d : ℕ, 1 ≤ d → ∀ T : ℕ, κ * (d : ℝ) ≤ T →
      ∀ A : RandAlgorithm d (Bool × Bool),
        (∀ I : Instance d, A.ProfitIntegrable twoBit I T) →
          ∃ I : Instance d,
            c * (d : ℝ) * Real.log (Real.log ((T : ℝ) / d)) ≤ A.expProfitRegret twoBit I T := by sorry

end CtxBilateralTrade
