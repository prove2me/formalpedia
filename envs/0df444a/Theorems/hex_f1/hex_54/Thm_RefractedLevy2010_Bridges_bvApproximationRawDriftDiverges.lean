-- Prove2me | Theorems.hex_f1.hex_54.Thm_RefractedLevy2010_Bridges_bvApproximationRawDriftDiverges
-- name    : RefractedLevy2010.Bridges.bvApproximationRawDriftDiverges
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:32:01.754534+00:00
-- url     : https://prove2.me/theorems/f154eb62-0eac-58ca-9301-18aefc4eb71b
-- title:
--   The compensated positive raw drifts diverge in unbounded variation
-- statement:
--   The compensated positive raw drifts diverge in unbounded variation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.bvApproximationRawDriftDiverges (ν : Measure ℝ) (c σ : ℝ) (hσ : 0≤σ)
    (hUBV : ¬(σ=0 ∧ (∫⁻ z in Ioo (-1:ℝ) 0,ENNReal.ofReal |z| ∂ν)<⊤))
    (r : ℕ → ℝ) (hr : ∀ n,0<r n) (hR : Antitone r) (hr0 : Tendsto r atTop (𝓝 0))
    (hFin : ∀ n, IntegrableOn (fun z => -z) (Ioo (-1:ℝ) 0 ∩ Iic (-r n)) ν)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => c + (∫ z in Ioo (-1:ℝ) 0 ∩ Iic (-r n), -z ∂ν) + σ*(m n:ℝ))
      atTop atTop  := by sorry
