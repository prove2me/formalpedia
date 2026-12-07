-- Prove2me | Theorems.hex_fe.hex_95.Thm_Kyprianou_Ch10_Grey_compound_transition_floor_and_atom
-- name    : Kyprianou.Ch10.Grey.compound_transition_floor_and_atom
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:11:34.721676+00:00
-- url     : https://prove2.me/theorems/fe9532dd-66ee-5b74-8153-0938eefedd32
-- title:
--   The compound branching transition has the deterministic floor and its exact atom
-- statement:
--   Read the floor from the Laplace upper bound and the no-jump atom from the exact shifted transform limit.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.compound_transition_floor_and_atom {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (t : Time) (u : Time → ℝ) (c k : ℝ)
    (hL : ∀ (x q : Time), laplace Y x t q = expNegMass (u q).toNNReal (x : Mass))
    (hLo : ∀ q : Time, (q : ℝ)*Real.exp (-c*(t : ℝ)) ≤ u q)
    (hK : Tendsto (fun q : Time => u q - (q : ℝ)*Real.exp (-c*(t : ℝ))) atTop (nhds k))
    (x : Time) :
    let a := ((x : ℝ)*Real.exp (-c*(t : ℝ))).toNNReal
    (∀ᵐ z ∂transition Y t x, (a : Mass) ≤ z) ∧
    transition Y t x {(a : Mass)} = ENNReal.ofReal (Real.exp (-((x : ℝ)*k))) := by sorry
