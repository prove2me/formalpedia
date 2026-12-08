-- Prove2me | Theorems.hex_fb.hex_10.Thm_LoeffenRenaud2010_Bridges_actual_avram_fixed_width_scale_ratios
-- name    : LoeffenRenaud2010.Bridges.actual_avram_fixed_width_scale_ratios
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:58:07.939658+00:00
-- url     : https://prove2.me/theorems/fb10ad7f-926b-5afb-bf8c-e3b5ac42de1d
-- title:
--   The actual fixed-width scale ratios increase to the one-sided transform
-- statement:
--   Use the exact Chapter 8 source-family exit ratio and the genuine unrestricted upward passage transform on the canonical copy.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Mathlib.Tactic.Linarith
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D

open MeasureTheory Set Filter ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_fixed_width_scale_ratios {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hr : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (hconv : ConvexOn ℝ (Ici 0) X.ψ) (hψ0 : X.ψ 0 = 0)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    : (∀ x : ℝ, 0 < x → 0 < W x) ∧
      (∀ a : ℝ, 0 < a →
        MonotoneOn (fun x : ℝ => W x / W (x+a)) (Ioi 0) ∧
        (∀ x : ℝ, 0 < x → W x / W (x+a) ≤ Real.exp (-φ*a)) ∧
        Tendsto (fun x : ℝ => W x / W (x+a)) atTop (𝓝 (Real.exp (-φ*a)))) := by
  sorry
