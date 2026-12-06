-- Prove2me | Theorems.hex_e5.hex_63.Thm_Kyprianou_Ch09_B1_sourceRussianContinuationV1
-- name    : Kyprianou.Ch09.B1.sourceRussianContinuationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T23:23:13.507574+00:00
-- url     : https://prove2.me/theorems/e5638b70-c82c-5f75-9555-8ec809c4f423
-- title:
--   Optimal stopping from the Russian continuation kernel
-- statement:
--   Use the evaluated fresh kernel, factorisation at actual stops and first drawdown contact to verify the positive-barrier strategy.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

/-- Sound optimality verification in the positive-barrier case from the
actual original-measure clock kernel. Works for negative ψ(1) too. -/

theorem Kyprianou.Ch09.B1.sourceRussianContinuationV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (q x z : ℝ) (W : ℝ → ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hq : ψ 1 < q) (hq0 : 0 < q) (hx : 0 ≤ x) (hW : IsScale ψ q W)
    (hZ : Continuous (scaleZ q W))
    (H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞) (hHm : Measurable H)
    (hH : ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ (a t : ℝ),
        let u := Real.toNNReal t
        let M := max a (sSup (f '' Icc 0 u))
        H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0)
    (hFresh : ∀ a ≥ 0,
      (∫⁻ f, ∫⁻ t, H ((a,f),t) ∂expMeasure q ∂(P.map (fun w s => X s w))) =
        ENNReal.ofReal (Real.exp a * scaleZ q W (z-a)))
    (hτ : AdmissibleFiniteStop P F (firstStrictReflectedAbove X x z)) :
    russianValue P F X q x = Real.exp x * scaleZ q W (z-x) ∧
      (∫ w, russianGain X q x (firstStrictReflectedAbove X x z) w ∂P) =
        Real.exp x * scaleZ q W (z-x) := by sorry
