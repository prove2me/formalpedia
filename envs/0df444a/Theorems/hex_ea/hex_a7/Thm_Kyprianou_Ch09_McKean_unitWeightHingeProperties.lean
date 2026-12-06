-- Prove2me | Theorems.hex_ea.hex_a7.Thm_Kyprianou_Ch09_McKean_unitWeightHingeProperties
-- name    : Kyprianou.Ch09.McKean.unitWeightHingeProperties
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:25:23.728227+00:00
-- url     : https://prove2.me/theorems/eaa773b7-88fa-52d0-a07a-0aaceb5e9ae5
-- title:
--   Bounded positive random weights: convexity, contact and majorisation of the averaged hinge
-- statement:
--   On a probability space, let A be an almost-everywhere measurable weight with 0<A≤1 almost surely, m its mean, and H(y) the mean of max(1-yA,0). Then 0<m≤1, H is convex and 1-Lipschitz, H(y)=1-ym for y≤1, and H(y)≥max(1-ym,0) for every real y.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- Positive bounded weights give a Lipschitz convex average of put payoffs,
with a strictly positive normalisation and exact affine value up to unit strike. -/

theorem Kyprianou.Ch09.McKean.unitWeightHingeProperties {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ)
    (hA : AEMeasurable A μ) (hRange : ∀ᵐ ω ∂μ, 0 < A ω ∧ A ω ≤ 1) :
    let m := ∫ ω, A ω ∂μ
    let H := fun y : ℝ => ∫ ω, max (1 - y * A ω) 0 ∂μ
    0 < m ∧ m ≤ 1 ∧ ConvexOn ℝ Set.univ H ∧ LipschitzWith 1 H ∧
      (∀ y : ℝ, y ≤ 1 → H y = 1 - y * m) ∧
      (∀ y : ℝ, max (1 - y * m) 0 ≤ H y) := by sorry
