-- Prove2me | Theorems.hex_f5.hex_34.Thm_Kyprianou_Ch10_Grey_small_state_observation_bound
-- name    : Kyprianou.Ch10.Grey.small_state_observation_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:03:04.119604+00:00
-- url     : https://prove2.me/theorems/f534e6cf-b81a-534a-86f7-ae58fc7e473f
-- title:
--   A small population anywhere on an observation grid controls later positive mass
-- statement:
--   Combine the original natural-history Markov law with the small-state transition bound, then apply the countable first-observation estimate.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.small_state_observation_bound {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι] [Countable ι]
    (Y : CSBPRaw Ω) (hM : HasPathMarkov Y) (u : ℝ → Time → ℝ)
    (hu : ∀ r : Time, 0 ≤ u (r : ℝ) 1)
    (hL : ∀ x t θ : Time, laplace Y x t θ =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (x t δ ε : Time) (hδ : 0 < δ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ r ≤ t, u (r : ℝ) 1 ≤ C)
    (s : ι → Time) (hs : Monotone s) (hst : ∀ i, s i ≤ t) :
    Y.law x ((⋃ i, {w | Y.process (s i) w ≤ (ε : Mass)}) ∩
      {w | (δ : Mass) ≤ Y.process t w}) ≤
      ENNReal.ofReal (C * (ε : ℝ)) / ENNReal.ofReal (1 - Real.exp (-(δ : ℝ))) := by sorry
