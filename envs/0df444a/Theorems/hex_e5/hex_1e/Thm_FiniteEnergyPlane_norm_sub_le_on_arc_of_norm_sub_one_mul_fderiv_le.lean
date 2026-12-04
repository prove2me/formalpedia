-- Prove2me | Theorems.hex_e5.hex_1e.Thm_FiniteEnergyPlane_norm_sub_le_on_arc_of_norm_sub_one_mul_fderiv_le
-- name    : FiniteEnergyPlane.norm_sub_le_on_arc_of_norm_sub_one_mul_fderiv_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T13:34:40.657017+00:00
-- url     : https://prove2.me/theorems/e51e9eac-6971-50a8-b252-71ab78211a0a
-- title:
--   Oscillation on arcs around a boundary point of the unit disk from a weighted gradient bound
-- statement:
--   Let $E$ be a real normed space, $s>0$ and $\eta\ge0$. Let
--   $$A=\{z\in\mathbb{C} : |z-1|=s,\ |z|\le1\}$$
--   be the arc of the circle of radius $s$ about the boundary point $1$ that lies in the closed unit disk. Let $f:\mathbb{C}\to E$ be continuous on $A$, differentiable at every point of $A$ with $|z|<1$, and
--   $$|z-1|\,\|Df(z)\|\le\eta\qquad\text{for those points.}$$
--   Then
--   $$\|f(z)-f(w)\|\le\pi\eta\qquad\text{for all }z,w\in A .$$
--
--   Role: controls the oscillation of a map on the arcs $|z-1|=s$ near a boundary point of the disk by a weighted gradient bound. It is the boundary counterpart of the circle estimate `FiniteEnergyPlane.norm_sub_le_of_norm_mul_fderiv_le`.
--
--   **Formalization Note** The arc is `sphere 1 s ∩ closedBall 0 1`. Differentiability and the bound are required only at the points of the arc in `ball 0 1`; at the end points on the unit circle only continuity (within the arc) is assumed. $\|Df\|$ is the operator norm of `fderiv ℝ f z`.
-- source:
--   Elementary; used in H. Hofer, Invent. Math. 114 (1993), proof of Theorem 32

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.MeanValue

namespace FiniteEnergyPlane

open Metric
open scoped Real

/-- Oscillation on arcs around a boundary point of the unit disk. Let `s > 0`, `η ≥ 0`, and let
`f : ℂ → E` be continuous on the arc `A = {z : |z - 1| = s, |z| ≤ 1}`, differentiable at the points
of `A` in the open unit disk with `|z - 1| ‖Df(z)‖ ≤ η` there. Then `‖f z - f w‖ ≤ π η` for all
`z, w ∈ A`. -/
theorem norm_sub_le_on_arc_of_norm_sub_one_mul_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) (s η : ℝ) (hs : 0 < s) (hη : 0 ≤ η)
    (hc : ContinuousOn f (sphere 1 s ∩ closedBall 0 1))
    (hf : ∀ z ∈ sphere (1 : ℂ) s ∩ ball 0 1,
      DifferentiableAt ℝ f z ∧ ‖z - 1‖ * ‖fderiv ℝ f z‖ ≤ η) :
    ∀ z ∈ sphere (1 : ℂ) s ∩ closedBall 0 1, ∀ w ∈ sphere (1 : ℂ) s ∩ closedBall 0 1,
      ‖f z - f w‖ ≤ π * η := by
  sorry

end FiniteEnergyPlane
