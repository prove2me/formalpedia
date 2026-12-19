-- Prove2me | Theorems.hex_ef.hex_35.Thm_ProperEqExtensive_Sec3_lemma_3_5_core
-- name    : ProperEqExtensive.Sec3.lemma_3_5_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:23:42.845217+00:00
-- url     : https://prove2.me/theorems/ef35e6e3-10b0-59a1-9a52-aca7cdf36d4f
-- title:
--   Lemma 3.5 core: $1-\langle w,z^*\rangle-2t^*\ge(1-2\epsilon)\lambda_{i^*}$
-- statement:
--   This is the key inequality in the proof of Lemma 3.5 (the "partition exists" case of the Partition reduction).
--
--   Let $w\in\mathbb Z^d$ and let
--
--   $$X=\{(t,z)\in[0,1]\times\mathbb R^d:\ \|z\|_\infty\le1-t,\ \langle w,z\rangle\le1-t\}.$$
--
--   Let $s_j=(t_j,z_j)\in X$ for $j$ in a finite index set, let $\lambda$ be a probability vector on the indices, and let
--
--   $$x^*=(t^*,z^*)=\sum_j\lambda_j s_j .$$
--
--   Suppose some index $i^*$ satisfies $\langle w,z_{i^*}\rangle\le0$; in the source, $z_{i^*}$ is a solution of the Partition instance, so $\langle w,z_{i^*}\rangle=0$. Suppose also $t^*\le\epsilon\,\lambda_{i^*}$ for some $\epsilon<1/2$. Then
--
--   $$1-\langle w,z^*\rangle-2t^*\ \ge\ (1-2\epsilon)\,\lambda_{i^*}.$$
--
--   In particular, if $\lambda_{i^*}>0$ (full support), then $1-\langle w,z^*\rangle-2t^*>0$. Player 2's payoff is affine in $y$ with slope proportional to this quantity. Hence an $\epsilon$-proper best response of player 2 puts weight at least $1-\epsilon$ on $y=1$, which is the conclusion $y^*\ge1-\epsilon$ of Lemma 3.5.
--
--   **Formalization Note** Points are `Fin (d+1) → ℝ` with coordinate $0$ equal to $t$, and $\langle w,z\rangle$ is `wz w ·`. The source's two facts, $1-\langle w,z^*\rangle\ge\lambda_{i^*}$ and $t^*\le\epsilon\lambda_{i^*}$, appear as the derived chain and as the hypothesis `ht` respectively.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 3.5 and its proof, p. 9 (PDF p. 11).

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem lemma_3_5_core {d : ℕ} {ι : Type} [Fintype ι] (w : Fin d → ℤ)
    (s : ι → Fin (d + 1) → ℝ) (hs : ∀ j, s j ∈ partX w) (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hsum : ∑ j, lam j = 1)
    (x : Fin (d + 1) → ℝ) (hx : x = ∑ j, lam j • s j) (i0 : ι) (hwz : wz w (s i0) ≤ 0)
    (ε : ℝ) (hε : ε < 1 / 2) (ht : x 0 ≤ ε * lam i0) :
    (1 - 2 * ε) * lam i0 ≤ 1 - wz w x - 2 * x 0 := by sorry

end ProperEqExtensive.Sec3
