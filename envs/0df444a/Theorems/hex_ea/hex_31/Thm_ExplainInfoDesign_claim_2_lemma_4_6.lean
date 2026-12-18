-- Prove2me | Theorems.hex_ea.hex_31.Thm_ExplainInfoDesign_claim_2_lemma_4_6
-- name    : ExplainInfoDesign.claim_2_lemma_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:26:57.700489+00:00
-- url     : https://prove2.me/theorems/ea31c13c-a468-59d2-8d01-bf55007acfff
-- title:
--   Claim 2 (proof of Lemma 4.6) — the rectangles P^2_j make up a (2x)^m/((2x+1)^m − 1) fraction of Vol(Z_i) (corrected: x > 0)
-- statement:
--   **Claim (2)** in the proof of Lemma 4.6 (corrected at $x=0$). For the greedy construction run with $x>0$ on points $\mu^1,\dots,\mu^n\in[0,1/2]^m$, for every $i\le n$, at least $\frac{(2x)^m}{(2x+1)^m-1}$ of the volume of $Z_i$ is composed of the rectangles $\bigcup_{j=1}^iP^2_j$:
--   $$\mathrm{Vol}\Big(\bigcup_{j\le i}P^2_j\Big)\ge\frac{(2x)^m}{(2x+1)^m-1}\mathrm{Vol}(Z_i).$$
--
--   Differences from the source:
--   - generalization: μ^j the centroids of the convex parts P^1_j → any points μ^j ∈ [0, 1/2]^m; reason: claim (2) concerns the greedy construction only; centroids in the orthant [0,1/2]^m are one instance
--   - reading: p^i the farthest point from 0 on the ray from the origin to μ^i lying in Z_{i−1} → p^i = t* μ^i with t* = sup {t ∈ [0, 1] : t μ^i ∈ Z_{i−1}} (the segment from 0 to μ^i); reason: the proof uses that the new rectangle is disjoint from Z_{i−1} except at the boundary and that 2μ^i − p^i = (1 + 2y) p^i (p. 39), which need p^i between 0 and μ^i; beyond μ^i the corner 2μ^i − p^i can leave the orthant
--   - encoding: indices j = 1, …, n → 0-based indices j < n (P 0 = P^1_1, μ 0 = μ^1); reason: the same construction
--   - correction: x ≥ 0 with the ratio (2x)^m/((2x+1)^m − 1) → x > 0; reason: at x = 0 the printed ratio is the undefined expression 0/0, while the proof's application takes x = 1
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Claim 2 (proof of Lemma 4.6), p. 38 (PDF 39)

import Mathlib
import Definitions.hex_2b.hex_b5.Def_ExplainInfoDesign_Greedy
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Claim 2 (proof of Lemma 4.6)** (arXiv:2508.14196v4, p. 38; corrected at `x = 0`). For the
greedy construction of p. 37 run with parameter `x > 0` on points `μ^1, …, μ^n ∈ [0, 1/2]^m`,
for every `i ≤ n` at least
`(2x)^m / ((2x + 1)^m - 1)` of the volume of `Z_i` is composed of the rectangles
`⋃_{j ≤ i} P^2_j`: `Vol(⋃_{j ≤ i} P^2_j) ≥ (2x)^m/((2x+1)^m - 1) · Vol(Z_i)`.

**Formalization Note.** The claim is about the greedy construction only, so the `μ^j` are any
points of `[0, 1/2]^m` (in the paper, centroids of convex parts). The printed `x ≥ 0` is corrected
to `x > 0`: at `x = 0` its displayed ratio is the undefined expression `0/0`, and the proof's
application takes `x = 1`. -/
theorem claim_2_lemma_4_6 (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (μ : ℕ → (Fin m → ℝ))
    (horth : ∀ j < n, μ j ∈ Icc 0 (fun _ => 1 / 2)) (x : ℝ) (hx : 0 < x) :
    ∀ i ≤ n, (2 * x) ^ m / ((2 * x + 1) ^ m - 1) * volume.real (greedyZ x μ i) ≤
      volume.real (⋃ B ∈ greedyBoxes x μ i, B) := by sorry

end ExplainInfoDesign
