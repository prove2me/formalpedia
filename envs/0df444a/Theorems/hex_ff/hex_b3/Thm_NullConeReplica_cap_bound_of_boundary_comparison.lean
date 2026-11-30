-- Prove2me | Theorems.hex_ff.hex_b3.Thm_NullConeReplica_cap_bound_of_boundary_comparison
-- name    : NullConeReplica.cap_bound_of_boundary_comparison
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T08:32:43.061832+00:00
-- url     : https://prove2.me/theorems/ffb3a2ba-ced5-5a03-80b5-7711c3d8fff6
-- title:
--   Finite orthonormal cap count and mass from an integrated overlap comparison
-- statement:
--   Let $(e_i)$ be an orthonormal family and let $P$ be a finite set of indices. Write $q_i=\int |\langle e_i,v(y)\rangle|^2\,d\pi(y)$ for a field with $\int\|v(y)\|^2\,d\pi(y)\leq1$. Assume these integrands are integrable. Suppose $B\geq0$, $0\leq\varepsilon<m$, and each weight $w_i$ for $i\in P$ satisfies $m\leq w_i\leq Bq_i+\varepsilon$. Then
--
--   $$
--   |P|\leq\frac{B}{m-\varepsilon},\qquad
--   \sum_{i\in P}w_i\leq\frac{Bm}{m-\varepsilon}.
--   $$
--
--   This conditional bound gives the count and mass estimates at a finite cut of the boundary comparison.
-- source:
--   Original Prove2Me finite-cut boundary comparison motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Appendix D.3, Eqs. (D.48)–(D.49), https://arxiv.org/html/2611.34924v1#A4.E48.

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped Topology

theorem NullConeReplica.cap_bound_of_boundary_comparison {α ι H : Type*} [MeasurableSpace α] (π : Measure α)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : ι → H) (he : Orthonormal ℂ e)
    (P : Finset ι) (v : α → H) (w : ι → ℝ)
    (tests : ∀ i ∈ P, Integrable (fun x => ‖inner ℂ (e i) (v x)‖^2) π)
    (hv : Integrable (fun x => ‖v x‖^2) π) (budget : (∫ x, ‖v x‖^2 ∂π) ≤ 1)
    {m ε B : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (small : ε < m)
    (floorBound : ∀ i ∈ P, m ≤ w i)
    (boundary : ∀ i ∈ P, w i ≤ B*(∫ x, ‖inner ℂ (e i) (v x)‖^2 ∂π) + ε) :
    (P.card : ℝ) ≤ B / (m-ε) ∧ (∑ i ∈ P, w i) ≤ B*m / (m-ε) := by sorry
