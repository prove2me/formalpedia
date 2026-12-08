-- Prove2me | Theorems.hex_eb.hex_84.Thm_Noba2018_Periodic_Bridges_positiveRootInverseDerivative
-- name    : Noba2018.Periodic.Bridges.positiveRootInverseDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:09:42.297572+00:00
-- url     : https://prove2.me/theorems/eb84a4e7-3db3-5fbd-a2c0-9459770c7994
-- title:
--   Derivative of the positive root of a convex Laplace exponent
-- statement:
--   Use the positive secant slope, continuity of the inverse on positive levels, and local inverse differentiation.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.positiveRootInverseDerivative (ψ Φ : ℝ → ℝ) (q : ℝ) (hq : 0 < q)
    (hzero : ψ 0 = 0) (hconv : ConvexOn ℝ (Ici 0) ψ)
    (hroot : ∀ p > 0, 0 < Φ p ∧ ψ (Φ p) = p ∧
      ∀ t ≥ 0, (Φ p < t ↔ p < ψ t))
    (hd : DifferentiableAt ℝ ψ (Φ q)) :
    0 < deriv ψ (Φ q) ∧ HasDerivAt Φ (1/deriv ψ (Φ q)) q := by sorry
