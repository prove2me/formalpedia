-- Prove2me | Theorems.hex_f4.hex_44.Thm_Kyprianou_Ch04_exercise45PhysicalCutoffPathFunctionalV1
-- name    : Kyprianou.Ch04.exercise45PhysicalCutoffPathFunctionalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:36:24.701213+00:00
-- url     : https://prove2.me/theorems/f444dee8-a6bd-487d-8aa5-fea6ec5d8950
-- title:
--   Universal Borel functional for compensated finite-cutoff states
-- statement:
--   Universal Borel functional for compensated finite-cutoff states
-- source:
--   Kyprianou Exercise 4.5 original-space reconstruction

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- The entire compensated finite-cutoff state is a universal measurable path functional. -/
theorem Kyprianou.Ch04.exercise45PhysicalCutoffPathFunctionalV1 (ν : Measure ℝ) (b : ℝ) (T : NNReal) (e : ℝ) (he : 0 < e) :
    ∃ G : (NNReal → ℝ) → ℝ, Measurable G ∧
      ∀ (f l : NNReal → ℝ),
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, 0 < t → Tendsto f (nhdsWithin t (Iio t)) (nhds (l t))) →
        let N := Kyprianou.Ch04.pathJumpMeasure (fun t (_ : Unit) => f t)
          (fun t (_ : Unit) => l t) ()
        IntegrableOn Prod.snd (Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|}) N →
        IntegrableOn Prod.snd (Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1}) N →
        G f = b * (T : ℝ) +
          (∫ z in Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|}, z.2 ∂N) +
          (∫ z in Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1}, z.2 ∂N) -
          (T : ℝ) * ∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν := by
  sorry
