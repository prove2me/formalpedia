-- Prove2me | Theorems.hex_e1.hex_ef.Thm_Renaud2019_Parisian_Bridges_convexDerivativeBoundaryCriterion
-- name    : Renaud2019.Parisian.Bridges.convexDerivativeBoundaryCriterion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:56:14.945009+00:00
-- url     : https://prove2.me/theorems/e1effe02-f108-58b3-af22-5609ee226834
-- title:
--   Positive minimizer criterion from the derivative equation
-- statement:
--   Combine convex derivative monotonicity, the mean value theorem and the right liminf of the scale derivative to characterize an interior minimum.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Data.EReal.Basic
import Mathlib.Tactic

open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.convexDerivativeBoundaryCriterion (g f : ℝ → ℝ) (θ p b : ℝ) (hp : 0 < p) (hb : 0 ≤ b)
    (hC : ContinuousOn g (Ici 0))
    (hD : ∀ x > 0, HasDerivAt g (θ*g x-p*f x) x)
    (hSC : StrictConvexOn ℝ (Ici 0) g)
    (hB : IsMinOn g (Ici 0) b) :
    0 < b ↔ ((θ*g 0/p : ℝ) : EReal) <
      Filter.liminf (fun y => (f y : EReal)) (𝓝[>] (0 : ℝ)) := by sorry
