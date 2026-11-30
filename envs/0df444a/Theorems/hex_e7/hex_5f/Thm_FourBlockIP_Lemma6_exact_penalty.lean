-- Prove2me | Theorems.hex_e7.hex_5f.Thm_FourBlockIP_Lemma6_exact_penalty
-- name    : FourBlockIP.Lemma6.exact_penalty
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:18:58.755155+00:00
-- url     : https://prove2.me/theorems/e75f2d77-7ac6-5b3d-923e-551d5e753edb
-- title:
--   Exact $\ell_1$-penalty for the slack variables over a finite feasible set (proof of Lemma 6 / Lig26 Lemma 18, problem (15))
-- statement:
--   Let $T$ be a finite set of feasible solutions of the penalized problem (15), let $v(a)\in\mathbb R$ be the original objective value $g(y)+f(x)$ of $a=(y,x,s)\in T$, and let $k(a)=\|s\|_1\in\mathbb Z_{\ge0}$ be its slack norm. Then there is a penalty weight $\alpha>0$ such that:
--
--   1. the penalized objective $v+\alpha k$ respects the slack norm strictly:
--   $$k(a)<k(b)\ \Longrightarrow\ v(a)+\alpha k(a)<v(b)+\alpha k(b)\qquad(a,b\in T);$$
--   2. if some $b\in T$ has $k(b)=0$, i.e. the original problem (14) is feasible within $T$, then every minimizer $a$ of $v+\alpha k$ over $T$ has $k(a)=0$, and $a$ minimizes $v$ among all $b\in T$ with $k(b)=0$.
--
--   In the proof of Lemma 6 (Lemma 18 of [Lig26]), slack variables $s$ with penalty $\delta(s)=\alpha\|s\|_1$ make every subproblem feasible. This statement justifies that optimal solutions of the penalized problem either certify infeasibility ($s\neq0$) or project to optimal solutions of the original problem ($s=0$).
--
--   **Formalization Note** The feasible set is abstracted to a finite index set $T$ with value $v$ and slack norm $k$. Finiteness holds in the application because all variables are bounded.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 3, pp. 20–21, proof of Lemma 18 (= Lemma 6 of the mission source), problem (15): 'δ(s) = α·‖s‖₁ is a separable convex penalty function for some sufficiently large α > 0. More specifically, we guarantee that g(y1) + f(x1) + δ(s1) < g(y2) + f(x2) + δ(s2) if ‖s1‖₁ < ‖s2‖₁ … The original problem (14) is feasible if and only if every optimal solution to (15) satisfies s = 0, in which case an optimal solution to (14) can be obtained by projecting'.

import Mathlib

namespace FourBlockIP.Lemma6

theorem exact_penalty {ι : Type} (T : Finset ι) (v : ι → ℝ) (k : ι → ℕ) :
    ∃ α : ℝ, 0 < α ∧
      (∀ a ∈ T, ∀ b ∈ T, k a < k b → v a + α * k a < v b + α * k b) ∧
      ∀ a ∈ T, (∀ b ∈ T, v a + α * k a ≤ v b + α * k b) →
        (∃ b ∈ T, k b = 0) → k a = 0 ∧ ∀ b ∈ T, k b = 0 → v a ≤ v b := by sorry

end FourBlockIP.Lemma6
