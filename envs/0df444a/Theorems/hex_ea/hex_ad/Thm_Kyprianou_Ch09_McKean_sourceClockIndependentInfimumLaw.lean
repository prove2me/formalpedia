-- Prove2me | Theorems.hex_ea.hex_ad.Thm_Kyprianou_Ch09_McKean_sourceClockIndependentInfimumLaw
-- name    : Kyprianou.Ch09.McKean.sourceClockIndependentInfimumLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T04:25:07.726015+00:00
-- url     : https://prove2.me/theorems/eaadd2dd-f6fa-5781-96a7-8151ae55f136
-- title:
--   Running-infimum law across measurable exponential clocks
-- statement:
--   Push the original path law and the two equal independent clock laws through a measurable running-infimum observer.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal ENNReal
set_option autoImplicit false

/-- At positive rates the killed-infimum exponential transform is
independent of the representation of the exponential clock, retaining
the actual path and corresponding joint-product measure. -/

theorem Kyprianou.Ch09.McKean.sourceClockIndependentInfimumLaw {Ω E A : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν] (μ : Measure A) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : ℝ≥0 → Ω → ℝ)
    (q : ℝ) (hq : 0 < q) (hX : SourceModel P X F)
    (e : E → WithTop ℝ≥0) (he : AEMeasurable e ν) (hd : McKeanDomain P ν X q e)
    (e' : A → WithTop ℝ≥0) (he' : AEMeasurable e' μ) (hd' : McKeanDomain P μ X q e') :
    ∀ b : ℝ, (∫ p : Ω × E, Real.exp (b*pathInfAt X (e p.2) p.1) ∂P.prod ν) =
      (∫ p : Ω × A, Real.exp (b*pathInfAt X (e' p.2) p.1) ∂P.prod μ) := by sorry
