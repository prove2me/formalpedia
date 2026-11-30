-- Prove2me | Theorems.hex_e0.hex_d7.Thm_HitRunGaps_Spectral_KV31_boundaryDistance_smul_ge
-- name    : HitRunGaps.Spectral.KV31.boundaryDistance_smul_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:40.435077+00:00
-- url     : https://prove2.me/theorems/e0d74b4c-c346-57b1-97a8-d219c6c4a6ab
-- title:
--   $\delta_K(ty)\ge r(1-t)$ for $B(0,r)\subseteq K$ convex
-- statement:
--   Let $n\ge1$, let $K\subset\mathbb R^n$ be a bounded convex set containing the open ball $B(0,r)$, and write $\delta(x)=\operatorname{dist}(x,\partial K)$ for the distance to the boundary. For every $y\in K$ and every $t\in[0,1]$,
--
--   $$\delta(t\,y)\ \ge\ r\,(1-t).$$
--
--   Since $ty + (1-t)B(0,r)\subseteq K$ by convexity, the open ball of radius $r(1-t)$ around $ty$ lies in the interior of $K$ and therefore misses $\partial K$. This is the geometric estimate used twice in the proof of Theorem 3.1: with $t=\|y\|_K$ (the gauge of $y$) it gives $\delta(y)\ge r(1-\|y\|_K)$, and with $t=\alpha=1-\tfrac1{2n}$ it gives $\delta\ge r/(2n)$ on $\alpha K$.
--
--   **Formalization Note.** Boundedness and $n\ge1$ guarantee that $\partial K$ is nonempty: for $K=\mathbb R^n$ the infimum distance to the empty boundary is $0$ in Mathlib, and the inequality would fail. No sign condition on $r$ is needed.
-- source:
--   Kook–Vempala, Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run, STOC 2027 submission #207 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/207.pdf), proof of Theorem 3.1, p. 10: "δ(y) ≥ r(1−‖y‖_K), since ‖y‖_K K + (1−‖y‖_K)B(0,r) ⊂ K" and "δ(x) ≥ r/(2n) for x ∈ αK".

import Definitions.hex_22.hex_72.Def_HitRunGaps_Spectral_Constants

open MeasureTheory
noncomputable section
open HitRunGaps.Spectral

namespace HitRunGaps.Spectral.KV31

theorem boundaryDistance_smul_ge {n : ℕ} (hn : 0 < n) {K : Set (Space n)} (hK : Convex ℝ K)
    (hbdd : Bornology.IsBounded K) {r : ℝ}
    (hB : Metric.ball 0 r ⊆ K) {y : Space n} (hy : y ∈ K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    r * (1 - t) ≤ boundaryDistance K (t • y) := by sorry

end HitRunGaps.Spectral.KV31
