-- Prove2me | Theorems.hex_e8.hex_eb.Thm_Kyprianou_Ch10_Grey_population_entrance_cumulant_semigroup
-- name    : Kyprianou.Ch10.Grey.population_entrance_cumulant_semigroup
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:15:44.953478+00:00
-- url     : https://prove2.me/theorems/e8eb18ca-fae9-5b0b-98a2-e4c2111e9402
-- title:
--   A later extinction entrance cumulant follows the actual branching flow
-- statement:
--   Use the deterministic-time Markov property on the zero event. The common entrance parameter at the future horizon enters the actual population Laplace transform; at unit start one can invert its exponential.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.population_entrance_cumulant_semigroup {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ x t θ : Time, laplace Y x t θ = expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (s t : Time) (hp : 0 < Y.law 1 {w | Y.process t w = 0}) :
    let v := fun r : Time => Real.toNNReal (-Real.log (Y.law 1 {w | Y.process r w = 0}).toReal)
    v (s+t) = Real.toNNReal (u (s : ℝ) (v t)) := by sorry
