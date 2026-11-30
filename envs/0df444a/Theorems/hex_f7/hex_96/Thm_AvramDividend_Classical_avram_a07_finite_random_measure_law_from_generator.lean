-- Prove2me | Theorems.hex_f7.hex_96.Thm_AvramDividend_Classical_avram_a07_finite_random_measure_law_from_generator
-- name    : AvramDividend.Classical.avram_a07_finite_random_measure_law_from_generator
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:34:11.136137+00:00
-- url     : https://prove2.me/theorems/f796fdfd-e1d9-5cc3-a015-8766bc8dd1e4
-- title:
--   Finite random measure law determined by generating pi-system evaluation laws
-- statement:
--   The joint law of evaluations on a generating pi-system containing the whole space determines the law of a finite random measure. This permits comparison with an independently constructed Poisson random measure at the level of distributions while preserving the original controlled process and filtration.
-- source:
--   Mathlib measure-valued measurability on a generating pi-system; measurable comap.

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory Set MeasurableSpace
open scoped ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_a07_finite_random_measure_law_from_generator
    {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace E]
    (P : Measure Ω₁) (Q : Measure Ω₂) (M : Ω₁ → Measure E) (N : Ω₂ → Measure E)
    (hM : Measurable M) (hN : Measurable N)
    (hMf : ∀ ω, M ω univ < ⊤) (hNf : ∀ ω, N ω univ < ⊤)
    (S : Set (Set E)) (hgen : (inferInstance : MeasurableSpace E) = generateFrom S)
    (hpi : IsPiSystem S) (hu : univ ∈ S)
    (hLaw : P.map (fun ω (A : S) => M ω A.1) =
      Q.map (fun ω (A : S) => N ω A.1)) :
    P.map M = Q.map N := by sorry
