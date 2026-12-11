-- Prove2me | Theorems.hex_dd.hex_39.Thm_Mata2024_Bridges_actualFirstMarkCoreEquation
-- name    : Mata2024.Bridges.actualFirstMarkCoreEquation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:36:45.798402+00:00
-- url     : https://prove2.me/theorems/dd39d425-3db3-5fb6-aad4-74c815b64417
-- title:
--   ActualFirstMarkCoreEquation
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem Mata2024.Bridges.actualFirstMarkCoreEquation {Ω Λ Ξ : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (Q : Measure Λ) (R : Measure Ξ) (μ : Measure ℝ)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] [IsProbabilityMeasure μ]
    (e r : ℝ) (he : e*e=1) (hr : 0 < r)
    (Y : Λ→ℝ≥0→ℝ) (J : Ξ→ℝ≥0→ℝ) (T A : Ξ→ℝ)
    (hYm : Measurable Y) (hJm : Measurable J)
    (hLaw : P.map (fun ω t => e*M.X t ω)=(Q.prod R).map (fun (p : Λ×Ξ) t => Y p.1 t+J p.2 t))
    (hT : AEMeasurable T R) (hA : AEMeasurable A R)
    (hM : R.map (fun w => (T w,A w))=(expMeasure r).prod μ)
    (hCore : ∀ᵐ w ∂Q, IsCadlag (Y w) ∧ Y w 0=0)
    (hMark : ∀ᵐ p ∂Q.prod R, let s := (T p.2).toNNReal
      IsCadlag (Y p.1) ∧ IsCadlag (fun t => Y p.1 t+J p.2 t) ∧
      Y p.1 0+J p.2 0=0 ∧ Y p.1 0=0 ∧ 0 < T p.2 ∧ A p.2=J p.2 s ∧ 0 < A p.2 ∧
      (∀ t < s,J p.2 t=0) ∧ (∀ t l : ℝ, 0 < t →
        Tendsto (fun u : ℝ => if u < 0 then 0 else Y p.1 u.toNNReal) (𝓝[<] t) (𝓝 l) →
          Y p.1 t.toNNReal ≤ l) ∧
      Tendsto (fun u : ℝ => if u < 0 then 0 else Y p.1 u.toNNReal) (𝓝[<] (s:ℝ)) (𝓝 (Y p.1 s)))
    (q b C : ℝ) (hq : 0 < q) (hb : 0 < b) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y,‖f y‖≤C) :
    let H := Hres M q b f
    let g (y : ℝ) := f y+r*(∫ z,H (min b (y+e*z)) ∂μ)
    Measurable g ∧ (∀ y,‖g y‖≤C+r*(C/q)) ∧
    ∃ G : ℝ×(ℝ≥0→ℝ)→ℝ, Measurable G ∧
      (∀ x (p : ℝ≥0→ℝ), IsCadlag p → p 0=0 →
        let U (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        let D : ℝ≥0∞ := strictBelow U 0 ()
        G (x,p)=∫ t in Ici (0:ℝ),
          if (t.toNNReal:ℝ≥0∞) < D then Real.exp (-(q+r)*t)*g (U t.toNNReal ()) else 0) ∧
      ∀ x∈Icc 0 b,H x=∫ w,G (x,fun t => e*Y w t) ∂Q := by sorry
