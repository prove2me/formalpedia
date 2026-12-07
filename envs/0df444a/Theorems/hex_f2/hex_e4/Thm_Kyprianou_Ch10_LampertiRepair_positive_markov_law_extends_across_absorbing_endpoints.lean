-- Prove2me | Theorems.hex_f2.hex_e4.Thm_Kyprianou_Ch10_LampertiRepair_positive_markov_law_extends_across_absorbing_endpoints
-- name    : Kyprianou.Ch10.LampertiRepair.positive_markov_law_extends_across_absorbing_endpoints
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:23:01.252487+00:00
-- url     : https://prove2.me/theorems/f2e44384-21f1-5349-bd3e-908fb775ffa1
-- title:
--   Extend the Markov law through absorbing population endpoints
-- statement:
--   On finite positive states apply the true Markov law; at zero and the cemetery the process remains absorbed.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.positive_markov_law_extends_across_absorbing_endpoints {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y Z : Ω → ℝ≥0∞) (hY : Measurable Y) (hZ : Measurable Z)
    (A : Set Ω) (B : Set ℝ≥0∞) (hB : MeasurableSet B) (K : ℝ≥0∞ → ℝ≥0∞)
    (hAbs : ∀ᵐ w ∂P, (Y w = 0 → Z w = 0) ∧ (Y w = ⊤ → Z w = ⊤))
    (hK0 : K 0 = B.indicator (fun _ => 1) 0)
    (hKtop : K ⊤ = B.indicator (fun _ => 1) ⊤)
    (hPos :
      P ((A ∩ {w | Y w ∈ Ioo (0 : ℝ≥0∞) ⊤}) ∩ Z ⁻¹' B) =
        ∫⁻ w in A ∩ {w | Y w ∈ Ioo (0 : ℝ≥0∞) ⊤}, K (Y w) ∂P) :
    P (A ∩ Z ⁻¹' B) = ∫⁻ w in A, K (Y w) ∂P := by
  sorry
