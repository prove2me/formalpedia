-- Prove2me | Theorems.hex_fa.hex_a0.Thm_CondConvexRisk_Representation_FS_l2_sep_ball
-- name    : CondConvexRisk.Representation.FS.l2_sep_ball
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:39:06.017526+00:00
-- url     : https://prove2.me/theorems/faa0e9d2-c645-572e-a094-9a11ae58f637
-- title:
--   Strict separation in $L^2$ of a closed convex $L^\infty$-bounded set from an $L^\infty$-ball
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space and let $Q\subseteq L^2(P)$ be a convex set that is closed in the $L^2$-norm. Assume that every $q\in Q$ satisfies $|q|\le R$ $P$-a.s. for a common constant $R$, and let $r\ge 0$ be such that no $q\in Q$ satisfies $|q|\le r$ $P$-a.s. (i.e. $Q$ is disjoint from the $L^\infty$-ball $B_r=\{g:\|g\|_\infty\le r\}$). Then there is $z\in L^2(P)$ with
--
--   $$\langle z,q\rangle=E_P[zq]\ge 2\quad\text{for all }q\in Q,\qquad r\,E_P|z|\le 2 .$$
--
--   This is the single-step separation used in the Krein–Šmulian argument: the $L^\infty$-bounded closed convex set $Q$ is strictly separated from the ball $B_r$ by a functional whose $L^1$-norm is at most $2/r$.
--
--   **Formalization Note** $L^2$ is Mathlib's `Lp ℝ 2 P`; a.s. bounds refer to the canonical representative of the class.
-- source:
--   Föllmer–Schied, Stochastic Finance (2002), proof of Theorem 4.26 ((c)⇒(d), Krein–Šmulian step); auxiliary Hilbert-space separation lemma used in the Krein–Šmulian argument (Conway, A Course in Functional Analysis, Thm V.12.1)

import Mathlib

open MeasureTheory Filter Topology

namespace CondConvexRisk.Representation.FS

theorem l2_sep_ball {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Set (Lp ℝ 2 P)) (hQc : Convex ℝ Q) (hQcl : IsClosed Q) (R r : ℝ)
    (hR : ∀ q ∈ Q, ∀ᵐ ω ∂P, |q ω| ≤ R) (hr : 0 ≤ r)
    (hdisj : ∀ q ∈ Q, ¬ ∀ᵐ ω ∂P, |q ω| ≤ r) :
    ∃ z : Lp ℝ 2 P, (∀ q ∈ Q, 2 ≤ inner ℝ z q) ∧ r * ∫ ω, |z ω| ∂P ≤ 2 := by sorry

end CondConvexRisk.Representation.FS
