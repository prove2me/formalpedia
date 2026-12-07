-- Prove2me | Theorems.hex_f2.hex_63.Thm_Kyprianou_Ch10_Grey_small_laplace_limit_gives_finite_population
-- name    : Kyprianou.Ch10.Grey.small_laplace_limit_gives_finite_population
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T13:02:16.029886+00:00
-- url     : https://prove2.me/theorems/f2638fc6-a371-55c6-92ea-8fd4b075d053
-- title:
--   A unit small-parameter Laplace limit excludes infinite population
-- statement:
--   Apply dominated convergence along positive parameters and identify the limit as the finite-state probability.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.small_laplace_limit_gives_finite_population {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Mass) (hZ : Measurable Z)
    (hL : Tendsto (fun θ : Time => ∫⁻ w, expNegMass θ (Z w) ∂P)
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds 1)) :
    ∀ᵐ w ∂P, Z w ≠ ⊤ := by sorry
