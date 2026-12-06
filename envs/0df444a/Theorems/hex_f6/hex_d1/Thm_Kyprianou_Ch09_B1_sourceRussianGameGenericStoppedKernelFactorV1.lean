-- Prove2me | Theorems.hex_f6.hex_d1.Thm_Kyprianou_Ch09_B1_sourceRussianGameGenericStoppedKernelFactorV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGameGenericStoppedKernelFactorV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T05:22:53.165215+00:00
-- url     : https://prove2.me/theorems/f6d1326b-2724-5815-9448-216d1e742e9b
-- title:
--   Stopped game kernel on the original source
-- statement:
--   Use the path restart and residual-clock tail occupation to identify the fresh kernel after an admissible stop.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.Probability.Distributions.Exponential
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

theorem Kyprianou.Ch09.B1.sourceRussianGameGenericStoppedKernelFactorV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (q x z : ℝ) (v₀ : ℝ → ℝ) (hq : 0 < q) (hv₀ : Continuous v₀)
    (hX : ∀ t, Measurable (X t))
    (hGood : ∀ᵐ w ∂P, X 0 w = 0 ∧ (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)))
    (H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞) (hHm : Measurable H)
    (hH : ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ (a t : ℝ),
        let u := Real.toNNReal t
        let M := max a (sSup (f '' Icc 0 u))
        H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0) :
    let ρ := P.map (fun w t => X t w)
    let T := fun w => (τ w).untopD (0 : ℝ≥0)
    let U := fun w => (T w, X (T w) w, max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w))
    let V := fun w u => X (T w + u) w - X (T w) w
    let K := fun w t => H ((x,fun u => X u w),t)
    let C := fun w => Real.exp (-q * (T w : ℝ) + X (T w) w) *
      v₀ (max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w) - X (T w) w)
    Measurable U → Measurable V →
    P.map (fun w => (U w, V w)) = (P.map U).prod ρ →
    (∀ a ≥ 0, (∫⁻ f, ∫⁻ t, H ((a,f),t) ∂expMeasure q ∂ρ) =
      ENNReal.ofReal (v₀ a)) →
    AEMeasurable C P ∧
      (∫⁻ w, ∫⁻ t in Ioi (T w : ℝ), K w t ∂expMeasure q ∂P) =
        ∫⁻ w, ENNReal.ofReal (C w) ∂P := by sorry
