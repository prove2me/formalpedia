-- Prove2me | Theorems.hex_e0.hex_59.Thm_Kyprianou_Ch09_McKean_jointRestartKernel
-- name    : Kyprianou.Ch09.McKean.jointRestartKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:47:31.35031+00:00
-- url     : https://prove2.me/theorems/e0595732-55fc-5090-9fd0-2b09173dfc24
-- title:
--   Independent exponential clock and stopped-state future restart kernel
-- statement:
--   Under the product law of a finite stopped-state mark and its post-stop path, an arbitrary nonnegative measurable test conditioned on horizon survival is integrated against a fresh independent path and horizon at that state and weighted by exponential survival. The extended horizon at rate zero is allowed.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Theorems.hex_39.hex_8f.Thm_Kyprianou_Ch09_McKean_exponentialResidualMeasure
import Theorems.hex_91.hex_f4.Thm_Kyprianou_Ch09_McKean_independentClockResidualKernel
import Theorems.hex_33.hex_65.Thm_Kyprianou_Ch09_McKean_stoppedPathProductKernel
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Nonnegative payoffs evaluated at a finite state/future mark may use
a fresh independent future path and fresh horizon after the stopping mark.
The formula includes the q=0 infinite horizon. -/

theorem Kyprianou.Ch09.McKean.jointRestartKernel {Ω A S : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace S] (μ : Measure Ω) (ρ : Measure S) [SFinite ρ]
    (M : Measure (WithTop ℝ≥0)) [IsProbabilityMeasure M]
    (q : ℝ) (hM : ∀ s : ℝ≥0, M (Ioi (s : WithTop ℝ≥0)) =
      ENNReal.ofReal (Real.exp (-q * (s : ℝ))))
    (U : Ω → A) (Z : Ω → S) (hU : Measurable U) (hZ : Measurable Z)
    (hLaw : μ.map (fun ω => (U ω, Z ω)) = (μ.map U).prod ρ)
    (T : A → ℝ≥0) (hT : Measurable T)
    (H : (A × S) × WithTop ℝ≥0 → ℝ≥0∞) (hH : Measurable H) :
    let B := {p : Ω × WithTop ℝ≥0 | (T (U p.1) : WithTop ℝ≥0) < p.2}
    (∫⁻ p, B.indicator (fun w => H ((U w.1,Z w.1),
       w.2 - (T (U w.1) : WithTop ℝ≥0))) p ∂(μ.prod M)) =
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-q * (T (U ω) : ℝ))) *
      (∫⁻ z, ∫⁻ e, H ((U ω,z), e) ∂M ∂ρ) ∂μ := by sorry
