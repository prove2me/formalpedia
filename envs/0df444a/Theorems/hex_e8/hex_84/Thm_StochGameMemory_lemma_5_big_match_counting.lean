-- Prove2me | Theorems.hex_e8.hex_84.Thm_StochGameMemory_lemma_5_big_match_counting
-- name    : StochGameMemory.lemma_5_big_match_counting
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:59.564474+00:00
-- url     : https://prove2.me/theorems/e88432a6-3be1-55e1-be7b-e59eb0b39ebc
-- title:
--   Lemma 5 — in the Big Match, at most M + 1 of the pure strategies τ^i with t ≥ n_i give expected stage payoff ≥ δ (corrected: "ever" → "every")
-- statement:
--   **Lemma 5** (p. 17, PDF 18). In the Big Match, for every positive integer $M$, every memory process $(m_t)$ in $\mathcal M_M$, every $\delta>0$ and every $(m_t)$-based strategy $\sigma$ of Player 1, there are pure $(m_t)$-based strategies $\tau^i$ ($i\in\mathbb N$) of Player 2 and positive integers $n_i$ such that for every stage $t$,
--   $$\sum_{i}1_{\{r^i_t\ge\delta\}}1_{\{t\ge n_i\}}\le M+1,\qquad r^i_t:=E_{\sigma,\tau^i}r_t.\tag{34}$$
--
--   Differences from the source:
--   - reading: ∀ t ≥ n_i, Σ_{i=1}^∞ 1{r^i_t ≥ δ} 1{t ≥ n_i} ≤ M + 1 (i bound outside the sum) → ∀ t ≥ 1; reason: the quantifier is mis-scoped; the factor 1{t ≥ n_i} carries each threshold, and the proof ((35)-(36), PDF 19-20) gives at most M such i at every t
--   - correction: "ever memory process" → every memory process; reason: typo
--   - encoding: Σ_{i=1}^∞ 1{r^i_t ≥ δ} 1{t ≥ n_i} → Set.encard {i | n_i ≤ t ∧ δ ≤ r^i_t} (∞ when infinite); reason: a sum of indicators is the cardinality of the set where they are 1
--   - encoding: i ∈ ℕ = {1, 2, …} → i : ℕ from 0; reason: index shift
--   - reading: memory process (m_t) in 𝓜_M (never defined) → MemoryProcess with memories in Fin M and time-dependent updating σ_m(t, m_t, i_t, j_t, z_{t+1}); reason: the proof of Lemma 5 (PDF 19) uses memories in [M] = {1, …, M}; the section title allows a clock
--   - generalization: m_1 = 0 (w.l.o.g.) → any initial memory m₁ : Fin M; reason: m₁ = the first memory state gives the printed claim
--   - encoding: positive integer M → M : ℕ with m₁ : Fin M; reason: Fin M is nonempty exactly when M ≥ 1
--   - encoding: (m_t)-based strategy σ of Player 1 → MemStrategy: σ_α(t, z_t, m_t), time-dependent allowed; reason: the definition on PDF 8
--   - encoding: pure (m_t)-based strategy N × [M] → {0, 1} → PureMemStrategy M = ℕ → BMState → Fin M → Fin 2, played as a Dirac strategy on public histories; reason: actions in the absorbing states do not matter; in z₀ it is the paper's map
--   - encoding: the Big Match → bigMatch : StochasticGame BMState BMAct (Fin 2), play from z₀ = live; reason: the same game as an instance of the general game, so γ_n is the same object
--   - encoding: P_{σ,τ} on plays and memory sequences → Ionescu-Tulcea trajectory measure (Kernel.trajMeasure) on ℕ → Z × Mem × I × J, coordinate t−1 holding stage t; reason: same law: actions drawn independently given the public history, then z_{t+1} ~ p, then m_{t+1} ~ σ_m
-- source:
--   Hansen, Ibsen-Jensen and Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Lemma 5, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_76.hex_91.Def_StochGameMemory_BigMatch

open MeasureTheory ProbabilityTheory

namespace StochGameMemory

/-- **Lemma 5** (arXiv:2505.02623v1, p. 17, PDF 18). In the Big Match, for every positive integer
`M`, every memory process in `𝓜_M` (memories in `Fin M`, time-dependent updating allowed, initial
memory `m₁`; `m₁ : Fin M` forces `M ≥ 1`), every `δ > 0` and every `(m_t)`-based strategy `σ` of Player 1, there are pure
`(m_t)`-based strategies `τ^i` (`i ∈ ℕ`) of Player 2 and positive integers `n_i` such that at
every stage `t`, the number of indices `i` with `t ≥ n_i` and `r^i_t := E_{σ,τ^i} r_t ≥ δ` is at
most `M + 1` (inequality (34)). -/
theorem lemma_5_big_match_counting
    (M : ℕ) (m₁ : Fin M) (σm : MemoryProcess BMState BMAct (Fin 2) (Fin M))
    (δ : ℝ) (hδ : 0 < δ) (σα : MemStrategy BMState BMAct (Fin M)) :
    ∃ (τs : ℕ → PureMemStrategy M) (ns : ℕ → ℕ), (∀ i, 0 < ns i) ∧
      ∀ t : ℕ, 1 ≤ t →
        {i : ℕ | ns i ≤ t ∧ δ ≤ bmStageExp m₁ σm σα (τs i).toP2 t}.encard ≤ (M + 1 : ℕ∞) := by sorry

end StochGameMemory
