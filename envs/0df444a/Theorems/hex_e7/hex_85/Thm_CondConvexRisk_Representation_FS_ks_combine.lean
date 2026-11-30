-- Prove2me | Theorems.hex_e7.hex_85.Thm_CondConvexRisk_Representation_FS_ks_combine
-- name    : CondConvexRisk.Representation.FS.ks_combine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:39:06.766139+00:00
-- url     : https://prove2.me/theorems/e7852a6a-37a6-5309-8573-32b4908bdf64
-- title:
--   Combining a null sequence of cutting functionals into one $L^1$ functional (the $c_0$ step of Krein–Šmulian)
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space, let $S\subseteq L^2(P)$ be convex, and assume every $g\in S$ is essentially bounded. Let $(w_j)_{j\ge0}\subseteq L^2(P)$ satisfy
--
--   $$(j+1)\,E_P|w_j|\le c\qquad(j\in\mathbb N)$$
--
--   for a constant $c$, and assume that every $g\in S$ is cut by some $w_j$: $E_P[w_j g]>1$ for at least one $j$. Then there is an integrable $z$ with
--
--   $$E_P[z g]\ge 1\qquad\text{for all } g\in S.$$
--
--   In the Krein–Šmulian argument the map $g\mapsto (E_P[w_jg])_j$ sends bounded elements into $c_0$; separating the convex image from the open set $\{t:\sup_j t_j<1\}$ produces summable nonnegative weights $a_j$, and $z$ is a normalization of $\sum_j a_jw_j$.
-- source:
--   Föllmer–Schied, Stochastic Finance (2002), proof of Theorem 4.26 (Krein–Šmulian theorem, cf. Conway, A Course in Functional Analysis, Thm V.12.1, the c_0 separation step)

import Mathlib

open MeasureTheory Filter Topology

namespace CondConvexRisk.Representation.FS

theorem ks_combine {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Set (Lp ℝ 2 P)) (hS : Convex ℝ S) (hSb : ∀ g ∈ S, ∃ R : ℝ, ∀ᵐ ω ∂P, |g ω| ≤ R)
    (w : ℕ → Lp ℝ 2 P) (c : ℝ) (hw : ∀ j : ℕ, ((j : ℝ) + 1) * ∫ ω, |w j ω| ∂P ≤ c)
    (hcut : ∀ g ∈ S, ∃ j : ℕ, 1 < inner ℝ (w j) g) :
    ∃ z : Ω → ℝ, Integrable z P ∧ ∀ g ∈ S, 1 ≤ ∫ ω, z ω * g ω ∂P := by sorry

end CondConvexRisk.Representation.FS
