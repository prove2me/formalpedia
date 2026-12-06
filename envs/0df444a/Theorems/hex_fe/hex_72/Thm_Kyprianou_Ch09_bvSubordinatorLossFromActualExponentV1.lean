-- Prove2me | Theorems.hex_fe.hex_72.Thm_Kyprianou_Ch09_bvSubordinatorLossFromActualExponentV1
-- name    : Kyprianou.Ch09.bvSubordinatorLossFromActualExponentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:42:51.579179+00:00
-- url     : https://prove2.me/theorems/fe72626d-9589-5234-83ac-2c3c8fae1e67
-- title:
--   Laplace transform and positive first jump loss of the actual bounded-variation subordinator
-- statement:
--   Actual drift-minus-subordinator paths and the source Laplace law determine the subordinator Laplace transform. Positive mean makes the rate at parameter one strictly positive.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch09.bvSubordinatorLossFromActualExponentV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ)
    (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (Jm : Measure ℝ)
    (hBV : Kyprianou.Ch09.B1.IsBVNegativeLevy P X ψ d S Jm)
    (hm : Integrable (S 1) P) (hp : 0 < ∫ ω, S 1 ω ∂P) :
    let J := fun θ : ℝ => ∫ y in Ioi (0 : ℝ), 1 - Real.exp (-θ * y) ∂Jm
    (∀ t : ℝ≥0, ∀ᵐ ω ∂P, 0 ≤ S t ω) ∧ 0 < J 1 ∧
    (∀ θ : ℝ, 0 ≤ θ → ∀ t : ℝ≥0,
      Integrable (fun ω => Real.exp (-(θ * S t ω))) P ∧
      (∫ ω, Real.exp (-(θ * S t ω)) ∂P) = Real.exp (-(t : ℝ) * J θ)) := by sorry
