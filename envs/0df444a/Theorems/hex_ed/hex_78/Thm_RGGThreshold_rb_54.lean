-- Prove2me | Theorems.hex_ed.hex_78.Thm_RGGThreshold_rb_54
-- name    : RGGThreshold.rb_54
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:51:46.080122+00:00
-- url     : https://prove2.me/theorems/ed78e673-c828-507c-bbe1-0b234d37b335
-- title:
--   One-step expectation bound under Setup ($\star$) (Lemma 5.4)
-- statement:
--   For every $K>0$ there are $C>0$ and $B\in\mathbb N$ such that the following holds for all large $n$, all $p$ with $n^{-1/5}(\log n)^B\le p\le1/3$, all $d\ge\max(Cn^2p(\log n)^B,n^{12/5},n^3p^3)$, all $\tau$ with $\Pr[t\ge\tau]=p$ for $t\sim\sigma_d$ (so $\tau=c_{p,d}/\sqrt d$), every $H\in\mathcal E_w(K)$, every vertex $v$ with $v+1<n$, and every array $t$ whose first $v$ columns satisfy the projection event $\Pi_v$ (Definition 2.4, with threshold $10\sqrt{n\log n}/d$ in place of $10\sqrt{n\log d}/d$; 0-based columns, $W=W(t)$ the coordinate matrix).
--
--   Under Setup ($\star$) — the entries $t_{iv}$, $i>v$, independent with law $\sigma_{d-v}$ conditioned on the agreement of the edge $vi$ with $H$ — and with $W'$ the coordinate matrix after revealing column $v$,
--
--   $$\mathbb E_\star\Big[\mathbf 1_{T_{v+1}\wedge\Pi_{v+1}}\,e^{Z_{v+1}(W')-Z_v(W)}\prod_{v<i<j}\frac{\Phi_{v+1,ij}(W')}{\Phi_{v,ij}(W)}\Big]\le\exp\Big(\frac1{\sqrt d}\sum_{v<i<j}\lambda_{vi}\lambda_{vj}\lambda_{ij}+\frac1d\sum_{v<r}\sum_{v<i<j}\lambda_{vi}\lambda_{vj}\lambda_{ri}\lambda_{rj}\big(1+\lambda_{ij}(z_p-\lambda_{ij})+\lambda_{vr}(z_p-\lambda_{vr})\big)+C(\log n)^BR_{n,d,p}\Big).$$
--
--   This is Lemma 5.4 with its nonpositive term $-\frac1{2d}\sum\lambda_{vi}^2\lambda_{vj}^2\lambda_{ij}^2$ dropped; here $H$ is only assumed to satisfy conditions (i), (ii), (iv) of Definition 2.2.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), Lemma 5.4, p.19, proved in Sections 6–8

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw

open MeasureTheory

namespace RGGThreshold

open Classical in
theorem rb_54 : ∀ K : ℝ, 0 < K → ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d → (n : ℝ) ^ (12 / 5 : ℝ) ≤ d →
    (n : ℝ) ^ 3 * p ^ 3 ≤ d →
    ∀ τ : ℝ, (sphMarg d).real (Set.Ici τ) = p →
    ∀ H : SimpleGraph (Fin n), InEw K n p H →
    ∀ v : Fin n, v.val + 1 < n → ∀ t : Fin n → Fin n → ℝ, projWn d v.val (tW t) →
    ∫ u, (if truncW d (v.val + 1) (tW (colUpd t v u)) ∧ projWn d (v.val + 1) (tW (colUpd t v u))
      then phiProd p d H (v.val + 1) (v.val + 1) (tW (colUpd t v u)) /
          phiProd p d H (v.val + 1) v.val (tW t) *
        Real.exp (Zs p H (v.val + 1) (tW (colUpd t v u)) - Zs p H v.val (tW t))
      else 0) ∂(starLaw n d τ H v t) ≤
    Real.exp (lsumStep p d H v + C * Real.log n ^ B * Rerr n d p) := by sorry

end RGGThreshold
