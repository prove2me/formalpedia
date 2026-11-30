-- Prove2me | Theorems.hex_e1.hex_bb.Thm_MetricTSPSublinear_dual_complement_normalize
-- name    : MetricTSPSublinear.dual_complement_normalize
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:22:06.35115+00:00
-- url     : https://prove2.me/theorems/e1bb1340-d07e-5f0c-b711-50099f234e09
-- title:
--   Lemma 4.2: WLOG dual cuts avoid a fixed vertex $x$ (move $y_A$ to $y_{S\setminus A}$)
-- statement:
--   The normalization step at the start of the proof of **Lemma 4.2** of Azarmehr–Behnezhad: "Fix any vertex $x$. We can assume without loss of generality that dual solutions only assign non-zero values to $y_A$ with $x\notin A$. Otherwise, the value of $y_A$ can be transferred to $y_{V\setminus A}$."
--
--   **Setting.**
--
--   1. $d$ is a distance function on $\{0,\dots,n-1\}$ and $S$ is a point set (in the paper $S=V$).
--   2. $y$ is a feasible solution of the dual Cut LP (5) on $S$. That is, $y\ge0$; $y_A=0$ unless $\emptyset\ne A\subsetneq S$; and for all distinct $u,v\in S$,
--   $$\sum_{A:\,|A\cap\{u,v\}|=1}y_A\le d(u,v).$$
--   3. $x\in S$ is a fixed point.
--
--   **Claim.** There is a feasible dual solution $y'$ on $S$ with the same value, $\sum_Ay'_A=\sum_Ay_A$, such that $y'_A=0$ for every $A\ni x$.
--
--   Explicitly, $y'_A=y_A+y_{S\setminus A}$ for $A\subseteq S$ with $x\notin A$, and $y'_A=0$ otherwise. This normalization lets the uncrossing argument (`lemma_4_2_uncrossing`) keep $A\cup B$ a valid cut, since $x\notin A\cup B$.
--
--   **Formalization Note** The dual is `IsDualFeasible d S y` and the cuts are indexed by `Finset (Fin n)`. A cut $A$ and its complement $S\setminus A$ separate the same pairs of $S$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 4.1, proof of Lemma 4.2, first paragraph (p.12)

import Mathlib
import Definitions.hex_9b.hex_8a.Def_MetricTSPSublinear_IsDualFeasible

namespace MetricTSPSublinear

theorem dual_complement_normalize {n : ℕ} (d : Fin n → Fin n → ℝ) (S : Finset (Fin n))
    (y : Finset (Fin n) → ℝ) (hy : IsDualFeasible d S y) (x : Fin n) (hx : x ∈ S) :
    ∃ y' : Finset (Fin n) → ℝ, IsDualFeasible d S y' ∧ ∑ A, y' A = ∑ A, y A ∧
      ∀ A, x ∈ A → y' A = 0 := by sorry

end MetricTSPSublinear
