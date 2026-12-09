-- Prove2me | Theorems.hex_f4.hex_88.Thm_Noba2021_Bridges_independentLevySumCoordinateLaw
-- name    : Noba2021.Bridges.independentLevySumCoordinateLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:22:00.911397+00:00
-- url     : https://prove2.me/theorems/f48870d8-a85f-5599-8241-74547fc057b1
-- title:
--   Whole law of an independent Lévy sum from the split exponent
-- statement:
--   Characteristic-function factorization at each time identifies the one-time laws of the original process and the independent product construction; Lévy increments then identify their full coordinate laws.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_de.hex_46.Thm_Kyprianou_Ch01_independentLevyProductSum
import Theorems.hex_a9.hex_e6.Thm_Noba2021_Bridges_levyWholeCoordinateLaw
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.independentLevySumCoordinateLaw {Ω Λ Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Λ) (R : Measure Ξ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Λ → ℝ) (J : ℝ≥0 → Ξ → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y Q) (hJ : IsLevyProcess J R)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t)) (hJm : ∀ t, Measurable (J t))
    (h : ∀ t ξ, charFun (P.map (X t)) ξ=charFun (Q.map (Y t)) ξ*charFun (R.map (J t)) ξ) :
    P.map (fun ω t => X t ω) =
      (Q.prod R).map (fun p : Λ × Ξ => fun t => Y t p.1+J t p.2) := by sorry
