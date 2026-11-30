-- Prove2me | Theorems.hex_f7.hex_99.Thm_Kyprianou_Ch04_prmFiniteSimpleWindowAtomsV1
-- name    : Kyprianou.Ch04.prmFiniteSimpleWindowAtomsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:31:29.109338+00:00
-- url     : https://prove2.me/theorems/f79956b0-8440-5b7e-b9a9-5e9ba43b71e4
-- title:
--   prmFiniteSimpleWindowAtomsV1
-- statement:
--   A finite-intensity Poisson window has almost surely unit atoms with distinct time coordinates.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Set Filter LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch04.prmFiniteSimpleWindowAtomsV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (N : PoissonRandomMeasure.{0,0,0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B) (hf : ν B < ⊤) (H : NNReal) :
    ∀ᵐ w ∂P, ∃ F : Finset (ℝ × ℝ),
      (N.N w).restrict (Ioc (0:ℝ) (H:ℝ) ×ˢ B) = ∑ p ∈ F, Measure.dirac p ∧
      (∀ p ∈ F, p ∈ Ioc (0:ℝ) (H:ℝ) ×ˢ B) ∧
      (∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p = q) := by
  sorry
