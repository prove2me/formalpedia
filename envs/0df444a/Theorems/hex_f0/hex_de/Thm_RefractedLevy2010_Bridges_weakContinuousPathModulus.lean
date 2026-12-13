-- Prove2me | Theorems.hex_f0.hex_de.Thm_RefractedLevy2010_Bridges_weakContinuousPathModulus
-- name    : RefractedLevy2010.Bridges.weakContinuousPathModulus
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:41:31.227546+00:00
-- url     : https://prove2.me/theorems/f0de2e07-7a2c-5603-b03e-fb060d207409
-- title:
--   Continuous weak limits yield asymptotic path modulus bounds
-- statement:
--   Continuous weak limits yield asymptotic path modulus bounds.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.weakContinuousPathModulus {I : Type*} [MetricSpace I] [CompactSpace I] [MeasurableSpace C(I,ℝ)] [BorelSpace C(I,ℝ)]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → C(I,ℝ)) (Y : Ω' → C(I,ℝ))
    (hLaw : TendstoInDistribution X atTop Y (fun _ => P) Q)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop,
      P {ω | ∃ s t : I, dist s t ≤ δ ∧ ε ≤ dist (X n ω s) (X n ω t)} ≤ ENNReal.ofReal η  := by sorry
