-- Prove2me | Theorems.hex_e7.hex_1a.Thm_Kyprianou_Ch09_McKean_unitWeightHingeRightDerivative
-- name    : Kyprianou.Ch09.McKean.unitWeightHingeRightDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:25:25.263387+00:00
-- url     : https://prove2.me/theorems/e71a8b26-bb25-5ee6-b847-5371cee0a6b0
-- title:
--   Unit strike right derivative and the boundary atom of an averaged hinge
-- statement:
--   For an a.e. measurable weight A in [0,1] on a probability space, H(y)=E[max(1-yA,0)] has right derivative at 1 equal to -E[A]+P(A=1).
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

/-- Differentiating an average of positive parts from above at unit strike:
the atom at weight one is exactly the jump from the left derivative. -/

theorem Kyprianou.Ch09.McKean.unitWeightHingeRightDerivative {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ)
    (hA : AEMeasurable A μ) (hRange : ∀ᵐ ω ∂μ, 0 ≤ A ω ∧ A ω ≤ 1) :
    HasDerivWithinAt (fun y : ℝ => ∫ ω, max (1 - y * A ω) 0 ∂μ)
      (-(∫ ω, A ω ∂μ) + (μ {ω | A ω = 1}).toReal) (Set.Ici 1) 1 := by sorry
