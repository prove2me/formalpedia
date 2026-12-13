-- Prove2me | Theorems.hex_e8.hex_d9.Thm_RefractedLevy2010_Bridges_localSignedCausalConvolution
-- name    : RefractedLevy2010.Bridges.localSignedCausalConvolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:05:54.320199+00:00
-- url     : https://prove2.me/theorems/e8d9f513-32a9-50d9-ab0d-64213036b0e3
-- title:
--   Locally integrable signed causal convolutions against a scale profile are continuous
-- statement:
--   Locally integrable signed causal convolutions against a scale profile are continuous.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.localSignedCausalConvolution (J V : ℝ → ℝ) (hJ : Measurable J)
    (hiJ : ∀ R : ℝ, 0 ≤ R → IntegrableOn J (Ioc 0 R))
    (hV : ContinuousOn V (Ici 0)) (hV0 : ∀ x : ℝ, x < 0 → V x = 0)
    (hmV : MonotoneOn V (Ici 0)) (hnV : ∀ x, 0 ≤ V x) :
    (∀ x : ℝ, IntegrableOn (fun s => J s * V (x-s)) (Ioi 0)) ∧
    Continuous (fun x => ∫ s in Ioi (0 : ℝ), J s * V (x-s))  := by sorry
