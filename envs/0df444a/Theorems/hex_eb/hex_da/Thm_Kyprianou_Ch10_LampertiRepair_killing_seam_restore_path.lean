-- Prove2me | Theorems.hex_eb.hex_da.Thm_Kyprianou_Ch10_LampertiRepair_killing_seam_restore_path
-- name    : Kyprianou.Ch10.LampertiRepair.killing_seam_restore_path
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:29:37.664277+00:00
-- url     : https://prove2.me/theorems/ebdaaa1a-ff0e-582b-944b-19a7251a6785
-- title:
--   Measurable restoration of a killed path by an independent real continuation
-- statement:
--   Read the original live coordinates before killing and attach the fresh increments to the recovered left level afterwards.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.killing_seam_restore_path {D : Type*} [MeasurableSpace D]
    (L : (ℝ≥0 → ℝ × ℝ) → ℝ≥0∞) (hL : Measurable L)
    (seam : (ℝ≥0 → ℝ × ℝ) → ℝ) (hSeam : Measurable seam)
    (Z : ℝ≥0 × D → ℝ) (hZ : Measurable Z) :
    let restore (u : (ℝ≥0 → ℝ × ℝ) × D) (t : ℝ≥0) :=
      if (t : ℝ≥0∞) < L u.1 then (u.1 t).1 else
        seam u.1 + Z (t - (L u.1).toNNReal,u.2)
    Measurable (fun u => (restore u,L u.1)) ∧
    (∀ (f : ℝ≥0 → ℝ) (s : ℝ≥0) (v : ℝ) (w : D),
      let p (t : ℝ≥0) := if t < s then (f t,0) else (0,1)
      L p = (s : ℝ≥0∞) → seam p = v →
      restore (p,w) = fun t => if t < s then f t else v + Z (t-s,w)) ∧
    (∀ (f : ℝ≥0 → ℝ) (w : D),
      let p (t : ℝ≥0) := (f t,(0 : ℝ))
      L p = ⊤ → restore (p,w) = f) := by sorry
