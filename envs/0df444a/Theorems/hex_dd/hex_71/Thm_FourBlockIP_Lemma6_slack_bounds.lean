-- Prove2me | Theorems.hex_dd.hex_71.Thm_FourBlockIP_Lemma6_slack_bounds
-- name    : FourBlockIP.Lemma6.slack_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:54.785201+00:00
-- url     : https://prove2.me/theorems/dd718d27-0d4b-5708-b5f9-276ee3c2b19c
-- title:
--   Slack variables of the penalized subproblem lie in a box of radius $\|A\|_\infty\|u-l\|_\infty$ (proof of Lemma 6 / Lig26 Lemma 18)
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ with induced norm $\|A\|_\infty=\max_i\sum_j|A_{ij}|\le U$, let $l,u\in\mathbb Z^n$ with $u_j-l_j\le\sigma$ for all $j$, and let $\hat b\in\mathbb Z^m$. Consider the penalized subproblem constraints
--
--   $$Ax+s=\hat b,\qquad l\le x\le u,\qquad x\in\mathbb Z^n,\ s\in\mathbb Z^m .$$
--
--   1. The pair $x=l$, $s=\hat b-Al$ is feasible.
--   2. Every feasible pair $(x,s)$ satisfies
--   $$\|s-(\hat b-Al)\|_\infty\le U\sigma .$$
--
--   In the proof of Lemma 6 (Lemma 18 of [Lig26]), the first part supplies the initial feasible solution required by the optimization oracle. The second part bounds the slack variables, so that each subproblem has variable domains of length at most $(1+2U)\|u-l\|_\infty$ and can be solved within $T_{\mathrm{opt}}((1+2U)\|u-l\|_\infty)$.
--
--   **Formalization Note** The induced norm bound is stated row-wise as $\sum_j|A_{ij}|\le U$, and $\|u-l\|_\infty\le\sigma$ as $u_j-l_j\le\sigma$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 3, p. 21–22, proof of Lemma 18 (= Lemma 6 of the mission source): 'the constraints impose b̂ − Al − s = A(x − l), which shows that we may impose the bounds ‖s − (b̂ − Al)‖∞ ≤ ‖A‖∞‖u − l‖∞ … Note that x = l, s = b̂ − Al is a trivial initial feasible solution to the subproblem'.

import Mathlib

open Matrix

namespace FourBlockIP.Lemma6

theorem slack_bounds {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (U σ : ℕ)
    (hU : ∀ i, ∑ j, |A i j| ≤ (U : ℤ)) (l u : Fin n → ℤ) (hσ : ∀ j, u j - l j ≤ (σ : ℤ))
    (bh : Fin m → ℤ) :
    A *ᵥ l + (bh - A *ᵥ l) = bh ∧
    ∀ (x : Fin n → ℤ) (s : Fin m → ℤ), (∀ j, l j ≤ x j ∧ x j ≤ u j) → A *ᵥ x + s = bh →
      ∀ i, |s i - (bh - A *ᵥ l) i| ≤ (U : ℤ) * σ := by sorry

end FourBlockIP.Lemma6
