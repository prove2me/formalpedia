-- Prove2me | Theorems.hex_ff.hex_33.Thm_Noba2018_Periodic_Bridges_rightSecantFromLaplacePair
-- name    : Noba2018.Periodic.Bridges.rightSecantFromLaplacePair
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:30:23.04874+00:00
-- url     : https://prove2.me/theorems/ff332c8d-fa0c-5dc4-965b-cd037a95d60c
-- title:
--   Infinite right secant from a pair of Laplace bounds
-- statement:
--   Compare the Laplace transforms at two rates to bound the truncated integral, then use monotonicity of the input function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.rightSecantFromLaplacePair (F : ℝ → ℝ) (M c : ℝ) (hM : 1 ≤ M)
    (hc : Real.exp (1-M) < c) (hFn : ∀ t ≥ 0, 0 ≤ F t)
    (hFm : MonotoneOn F (Ici 0))
    (hLap : ∀ᶠ θ : ℝ in atTop,
      IntegrableOn (fun t => Real.exp (-θ*t)*F t) (Ioi 0) ∧
      IntegrableOn (fun t => Real.exp (-(M*θ)*t)*F t) (Ioi 0) ∧
      c*(∫ t in Ioi (0 : ℝ), Real.exp (-θ*t)*F t) ≤
         ∫ t in Ioi (0 : ℝ), Real.exp (-(M*θ)*t)*F t)
    (hLarge : Tendsto (fun θ : ℝ => θ^2*(∫ t in Ioi (0 : ℝ), Real.exp (-θ*t)*F t)) atTop atTop) :
    Tendsto (fun x : ℝ => F x/x) (𝓝[>] (0 : ℝ)) atTop := by sorry
