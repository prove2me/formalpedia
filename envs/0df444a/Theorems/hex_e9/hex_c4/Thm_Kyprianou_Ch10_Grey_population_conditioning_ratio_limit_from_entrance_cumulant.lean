-- Prove2me | Theorems.hex_e9.hex_c4.Thm_Kyprianou_Ch10_Grey_population_conditioning_ratio_limit_from_entrance_cumulant
-- name    : Kyprianou.Ch10.Grey.population_conditioning_ratio_limit_from_entrance_cumulant
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:56:35.512166+00:00
-- url     : https://prove2.me/theorems/e9c4d22f-3bc3-5ea8-b42b-6f5f1cb85428
-- title:
--   The population-conditioning ratio tends to the finite-time size bias
-- statement:
--   Separate the integrable normalized population term and the deterministic entrance-cumulant term. Dominated convergence and the known cumulant derivative identify their limiting product.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.population_conditioning_ratio_limit_from_entrance_cumulant {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → Time)
    (hZ : Measurable Z) (hI : Integrable (fun w => (Z w : ℝ)) P) (A : Set Ω)
    (x : Time) (hx : 0 < x) (v φ : Time → Time) (c : ℝ) (hc : 0 < c)
    (hv : Tendsto v atTop (nhdsWithin (0 : Time) (Ioi 0)))
    (hφ : Tendsto φ (nhdsWithin (0 : Time) (Ioi 0)) (nhdsWithin (0 : Time) (Ioi 0)))
    (hslope : Tendsto (fun q : Time => (φ q : ℝ) / (q : ℝ))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds c)) :
    Tendsto (fun s : Time =>
      (∫ w in A, 1 - Real.exp (-((v s : ℝ)*(Z w : ℝ))) ∂P) /
      (1 - Real.exp (-((φ (v s) : ℝ)*(x : ℝ))))) atTop
      (nhds (c⁻¹ * (∫ w in A, (Z w : ℝ)/(x : ℝ) ∂P))) := by sorry
