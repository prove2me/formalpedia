-- Prove2me | Theorems.hex_df.hex_ac.Thm_Kyprianou_Ch10_Grey_population_discounted_mesh_transform
-- name    : Kyprianou.Ch10.Grey.population_discounted_mesh_transform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:58:32.094082+00:00
-- url     : https://prove2.me/theorems/dfac643d-ab33-56cd-a811-325bb4410d34
-- title:
--   Finite population discounts on a deterministic grid have an exact recursive cumulant
-- statement:
--   Iterate the natural-history conditional Laplace formula, multiplying by the current-state discount at each step.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.population_discounted_mesh_transform {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (u : ℝ → Time → ℝ)
    (hL : ∀ z t q : Time, laplace Y z t q = expNegMass (u t q).toNNReal (z : Mass))
    (x h δ : Time) :
    let G : ℕ → Time → Ω → Mass := Nat.rec (fun s w => expNegMass δ (Y.process s w))
      (fun _ g s w => expNegMass δ (Y.process s w) * g (s+h) w)
    let v : ℕ → Time := Nat.rec δ (fun _ a => δ + (u h a).toNNReal)
    ∀ n s A, MeasurableSet[naturalPast Y s] A →
      (∫⁻ w in A, G n s w ∂Y.law x) = ∫⁻ w in A, expNegMass (v n) (Y.process s w) ∂Y.law x := by sorry
