-- Prove2me | Theorems.hex_df.hex_54.Thm_KIIDEdgeMatch_theorem_2_2
-- name    : KIIDEdgeMatch.theorem_2_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:10.319288+00:00
-- url     : https://prove2.me/theorems/df5407ad-547f-5cb8-a61f-afd94567c308
-- title:
--   Theorem 2.2 — Greedy is at most 0.5-competitive
-- statement:
--   **Theorem 2.2.** Greedy is at most $0.5$-competitive for online matching with KIID edge arrivals: for every $\delta>0$ and every $N$ there is a type-graph $G$ with $\nu(G)\ge N$ on which $\mathbb E[\mathrm{ALG}_{\mathrm{Greedy}}] \le (1/2+\delta)\cdot\mathbb E[\mathrm{OPT}]$.
--
--   Differences from the source:
--   - reading: 'Greedy is at most 0.5-competitive' (n sufficiently large, p. 7) → ∀ δ > 0, ∀ N, ∃ G with ν(G) ≥ N and E[ALG_Greedy] ≤ (1/2 + δ)·E[OPT]; reason: the proof's family (t = √n blocks) has ratio 0.5 + o(1) as n → ∞
--   - encoding: E[ALG], E[OPT] over KIID arrivals and the algorithm's internal randomness → finite uniform averages over E^m (`expect`) and the backward value recursion `algValue` over (arrival, decision) histories; reason: uniform i.i.d. arrivals give exactly these averages; a history-dependent selection probability is a behavioural strategy, which by Kuhn's theorem represents every randomized online algorithm
--   - encoding: every type-graph G(V, E) → finite types `V E : Type u` with a `TypeGraph V E`; reason: every finite instance is isomorphic to one in any universe
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Theorem 2.2, p. 8 (PDF 9)

import Mathlib
import Definitions.hex_d0.hex_e3.Def_KIIDEdgeMatch_Core_Arrivals
import Definitions.hex_7a.hex_8a.Def_KIIDEdgeMatch_Core_Algorithms

universe u

namespace KIIDEdgeMatch

open Classical

/-- **Theorem 2.2** (arXiv:2606.16537v1, p. 8, PDF 9): Greedy is at most 0.5-competitive for online
matching with KIID edge arrivals: for every `δ > 0` and every `N` there is an instance with
`ν(G) ≥ N` on which `E[ALG_Greedy] ≤ (1/2 + δ) · E[OPT]`. -/
theorem theorem_2_2 :
    ∀ δ : ℝ, 0 < δ → ∀ N : ℕ,
      ∃ (V E : Type u) (_ : Fintype V) (_ : Fintype E) (G : TypeGraph V E),
        N ≤ G.nu ∧ G.expAlg greedyAlg ≤ (1 / 2 + δ) * G.expOpt := by sorry

end KIIDEdgeMatch
