-- Prove2me | Theorems.hex_de.hex_cc.Thm_LogUtilityMarketMaker_lemma_3_3
-- name    : LogUtilityMarketMaker.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:22.975648+00:00
-- url     : https://prove2.me/theorems/decc190a-8f9c-534d-b4b6-65110888ed14
-- title:
--   Lemma 3.3 — w.p. $\ge1-\delta$: $|\hat U_2^t-U_2^t|\le\varepsilon$ and $C(q)\in[a^t,b^t]$ for all rounds
-- statement:
--   For $N\ge1$, $C_0>0$, an integral state $q:\{0,\dots,N-1\}\to\mathbb N$, $\varepsilon>0$ and $\delta>0$: with probability at least $1-\delta$ over Algorithm 3's samples, every round $t$ that Algorithm 2 executes has $|\hat U_2^t-U_2(\hat C^t)|\le\varepsilon$, and every bracket $[a^t,b^t]$ of the run contains $C(q)$.
--
--   Differences from the source:
--   - reading: for all t ≥ 1 → for every round the run executes (the error bound) and every bracket the run produces (the containment); reason: a^t, b^t, Ĉ^t and Û₂^t exist only for rounds the algorithm reaches; by Lemma 3.2 there are at most T of them
--   - reading: m = T·L²·log(2/δ)/(2ε²) samples → ⌈m⌉ samples, none when {j : q_j < q_max} is empty, with Û₂ := 0 when nothing is drawn; reason: a sample count is a natural number; with no index to sample U₂ is the empty sum 0; m rounds to 0 with T ≥ 1 and a nonempty sample set only for δ ≥ 2, where 1 − δ < 0
--   - reading: T = ⌈log₂(1/ε)⌉ → the natural-number ceiling (0 for ε ≥ 1); reason: as in Lemma 3.2
--   - reading: Algorithm 3 line 6, Sample m X_i s i.i.d. as long as X_i ≠ log(Ĉ − q_max) → each draw is an index uniform on {j : q_j < q_max}, the draws i.i.d.; reason: X_i = log(Ĉ − q_max) exactly when q_i = q_max, so rejection sampling from the uniform law on outcomes gives the uniform law on {j : q_j < q_max}; with the factor (N − s_qmax)/N the estimate Û₂ is unbiased for U₂
--   - encoding: probability over i.i.d. uniform samples, independent across rounds → the fraction of sample arrays (round, draw) ↦ index in {j : q_j < q_max} lying in the event; reason: the uniform distribution on the finite array is the product of the uniform laws of the draws
-- source:
--   Papireddygari, Wang, Waggoner and Pennock, Efficiency of Constant Log Utility Market Makers, arXiv:2510.12952v1, Lemma 3.3, PDF p. 6

import Mathlib
import Definitions.hex_50.hex_ef.Def_LogUtilityMarketMaker_BinarySearch

namespace LogUtilityMarketMaker

/-- arXiv:2510.12952v1, Lemma 3.3 (PDF p. 6): with probability at least `1 − δ` over Algorithm 3's
samples, every executed round `t` has `|Û₂^t − U₂(Ĉ^t)| ≤ ε` (`Ĉ^t` the midpoint of the round's
bracket), and every bracket `[a^t, b^t]` of the run contains `C(q)`. Quantities are integral
(`q : Fin N → ℕ`, §3). -/
theorem lemma_3_3 (N : ℕ) (hN : 1 ≤ N) (C0 : ℝ) (hC0 : 0 < C0) (q : Fin N → ℕ) (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) :
    1 - δ ≤ sampleProb C0 ε δ q (fun ω =>
      (∀ k : ℕ, ∀ a b : ℝ,
          alg2State C0 ε (natQmax q : ℝ) (sampledEstimate C0 ε δ q ω) k = .active a b →
          Real.exp ε < b / a →
          |sampledU2 C0 ε δ q ω k ((a + b) / 2) - U2 (realState q) ((a + b) / 2)| ≤ ε) ∧
      (∀ k : ℕ, ∀ a b : ℝ,
          alg2State C0 ε (natQmax q : ℝ) (sampledEstimate C0 ε δ q ω) k = .active a b →
          a ≤ cost C0 (realState q) ∧ cost C0 (realState q) ≤ b)) := by sorry

end LogUtilityMarketMaker
