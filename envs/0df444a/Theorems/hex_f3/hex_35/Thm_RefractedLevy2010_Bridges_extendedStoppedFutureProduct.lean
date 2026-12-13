-- Prove2me | Theorems.hex_f3.hex_35.Thm_RefractedLevy2010_Bridges_extendedStoppedFutureProduct
-- name    : RefractedLevy2010.Bridges.extendedStoppedFutureProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:10:14.990485+00:00
-- url     : https://prove2.me/theorems/f3356050-647c-5e0e-87ad-fdd840585649
-- title:
--   Stopped statistic and whole future law on a finite stopping event
-- statement:
--   Apply the finite strong Markov identity on increasing bounded stopping events and take their union. The original future law is unchanged.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.extendedStoppedFutureProduct {Ω H : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A) (hAF : ∀ ω ∈ A, T ω < ∞)
    (B : Ω → H) (hB : Measurable[hT.measurableSpace] B) :
    Measure.map (fun ω => (B ω,fun t : ℝ≥0 =>
      X.X ((T ω).toNNReal+t) ω-X.X (T ω).toNNReal ω)) (P.restrict A) =
      (Measure.map B (P.restrict A)).prod (Measure.map (fun ω => fun t : ℝ≥0 => X.X t ω) P)  := by sorry
