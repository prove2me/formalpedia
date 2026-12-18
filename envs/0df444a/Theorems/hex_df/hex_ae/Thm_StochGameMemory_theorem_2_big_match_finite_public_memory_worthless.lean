-- Prove2me | Theorems.hex_df.hex_ae.Thm_StochGameMemory_theorem_2_big_match_finite_public_memory_worthless
-- name    : StochGameMemory.theorem_2_big_match_finite_public_memory_worthless
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:43.243313+00:00
-- url     : https://prove2.me/theorems/dfae09c7-db5c-5029-842f-1bf835e10071
-- title:
--   Theorem 2 — in the Big Match every finite-public-memory strategy is worthless: a uniform mixture of pure (m_t)-based strategies holds lim sup γ_n ≤ δ
-- statement:
--   **Theorem 2** (p. 17, PDF 18). In the Big Match, for every positive integer $M$, every memory process $(m_t)$ in $\mathcal M_M$, every $\delta>0$ and every $(m_t)$-based strategy $\sigma$ of Player 1, there is a strategy $\tau$ of Player 2 such that
--   $$\limsup_{n\to\infty}\gamma_n(\sigma,\tau)\le\delta.\tag{32}$$
--   Moreover, such a $\tau$ can be chosen as a mixture of finitely many, not necessarily distinct, pure $(m_t)$-based strategies $\tau^1,\dots,\tau^k$, each selected with equal probability; its payoff is $\gamma_n=\frac1k\sum_{i=1}^k\gamma_n(\sigma,\tau^i)$.
--
--   Differences from the source:
--   - reading: a strategy τ of player 2 → a strategy on full public histories (P2Strategy); reason: the memory is public; the uniform mixture of pure (m_t)-based strategies is such a strategy
--   - encoding: γ_n of the uniform mixture of τ^1, …, τ^k → (1/k) Σ_i γ_n(σ, τ^i), with k ≥ 1 and τ : Fin k → PureMemStrategy M (repetitions allowed); reason: the mixture is drawn once at the start, so its law is the average of the k laws and γ_n is linear in the law
--   - encoding: lim sup_{n→∞} γ_n ≤ δ → limsup in EReal of the real sequence; reason: γ_n ∈ [0, 1], so this is the real lim sup; EReal avoids any junk value
--   - reading: memory process (m_t) in 𝓜_M (never defined) → MemoryProcess with memories in Fin M and time-dependent updating σ_m(t, m_t, i_t, j_t, z_{t+1}); reason: the proof of Lemma 5 (PDF 19) uses memories in [M] = {1, …, M}; the section title allows a clock
--   - generalization: m_1 = 0 (w.l.o.g.) → any initial memory m₁ : Fin M; reason: m₁ = the first memory state gives the printed claim
--   - encoding: positive integer M → M : ℕ with m₁ : Fin M; reason: Fin M is nonempty exactly when M ≥ 1
--   - encoding: (m_t)-based strategy σ of Player 1 → MemStrategy: σ_α(t, z_t, m_t), time-dependent allowed; reason: the definition on PDF 8
--   - encoding: pure (m_t)-based strategy N × [M] → {0, 1} → PureMemStrategy M = ℕ → BMState → Fin M → Fin 2, played as a Dirac strategy on public histories; reason: actions in the absorbing states do not matter; in z₀ it is the paper's map
--   - encoding: the Big Match → bigMatch : StochasticGame BMState BMAct (Fin 2), play from z₀ = live; reason: the same game as an instance of the general game, so γ_n is the same object
--   - encoding: P_{σ,τ} on plays and memory sequences → Ionescu-Tulcea trajectory measure (Kernel.trajMeasure) on ℕ → Z × Mem × I × J, coordinate t−1 holding stage t; reason: same law: actions drawn independently given the public history, then z_{t+1} ~ p, then m_{t+1} ~ σ_m
-- source:
--   Hansen, Ibsen-Jensen and Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Theorem 2, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_76.hex_91.Def_StochGameMemory_BigMatch

open MeasureTheory ProbabilityTheory Filter

namespace StochGameMemory

/-- **Theorem 2** (arXiv:2505.02623v1, p. 17, PDF 18). In the Big Match, for every positive integer
`M`, every memory process in `𝓜_M` (memories in `Fin M`, time-dependent updating allowed, initial
memory `m₁`; `m₁ : Fin M` forces `M ≥ 1`), every `δ > 0` and every `(m_t)`-based strategy `σ` of Player 1: there is a strategy
`τ` of Player 2 with `limsup_n γ_n(σ, τ) ≤ δ` (32); moreover `τ` can be chosen as the uniform
mixture of finitely many, not necessarily distinct, pure `(m_t)`-based strategies
`τ^1, …, τ^k`, whose `γ_n` is `(1/k) Σ_i γ_n(σ, τ^i)`. -/
theorem theorem_2_big_match_finite_public_memory_worthless
    (M : ℕ) (m₁ : Fin M) (σm : MemoryProcess BMState BMAct (Fin 2) (Fin M))
    (δ : ℝ) (hδ : 0 < δ) (σα : MemStrategy BMState BMAct (Fin M)) :
    (∃ τ : P2Strategy BMState (Fin M) BMAct (Fin 2),
      limsup (fun n : ℕ => ((bmGamma m₁ σm σα τ n : ℝ) : EReal)) atTop ≤ (δ : EReal)) ∧
    (∃ (k : ℕ) (_ : 0 < k) (τs : Fin k → PureMemStrategy M),
      limsup (fun n : ℕ =>
          (((1 / (k : ℝ)) * ∑ i, bmGamma m₁ σm σα (τs i).toP2 n : ℝ) : EReal)) atTop ≤
        (δ : EReal)) := by sorry

end StochGameMemory
