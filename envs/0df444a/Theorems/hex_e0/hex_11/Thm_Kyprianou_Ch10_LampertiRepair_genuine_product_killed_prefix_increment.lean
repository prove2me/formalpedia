-- Prove2me | Theorems.hex_e0.hex_11.Thm_Kyprianou_Ch10_LampertiRepair_genuine_product_killed_prefix_increment
-- name    : Kyprianou.Ch10.LampertiRepair.genuine_product_killed_prefix_increment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:58:16.80181+00:00
-- url     : https://prove2.me/theorems/e011bc0f-8023-5401-94f0-4a10b7f6ed19
-- title:
--   The actual driver with independent exponential killing has the exact tested increment law
-- statement:
--   On later survival the observed prefix equals the live raw prefix. Factor that event and the increment by independence and factor the two survival probabilities.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.genuine_product_killed_prefix_increment {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (Q : Measure ξ) [IsProbabilityMeasure Q] (ζ : ξ → Mass) (hζ : Measurable ζ)
    (k : Time) (hK : Killing.HasExponentialKilling Q ζ k)
    (x : ℝ) (s d : Time) (B : Set ({r : Time // r ≤ s} → ℝ × ℝ)) (hB : MeasurableSet B) :
    let V (t : Time) (p : Ω × ξ) : ℝ × ℝ :=
      if (t : Mass) < ζ p.2 then (X.path t p.1,0) else (0,1)
    let A := {p : Ω × ξ | (fun r : {r : Time // r ≤ s} => V r.1 p) ∈ B}
    let P := (X.law x).prod Q
    Measure.map (fun p => (V (s+d) p).1 - (V s p).1)
        (P.restrict (A ∩ {p | (V (s+d) p).2 = 0})) =
      P (A ∩ {p | (V s p).2 = 0}) •
        (Q {z | (d : Mass) < ζ z} • Measure.map (X.path d) (X.law 0)) := by sorry
