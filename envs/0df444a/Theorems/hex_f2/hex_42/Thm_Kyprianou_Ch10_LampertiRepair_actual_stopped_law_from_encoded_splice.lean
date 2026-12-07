-- Prove2me | Theorems.hex_f2.hex_42.Thm_Kyprianou_Ch10_LampertiRepair_actual_stopped_law_from_encoded_splice
-- name    : Kyprianou.Ch10.LampertiRepair.actual_stopped_law_from_encoded_splice
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:28:24.385369+00:00
-- url     : https://prove2.me/theorems/f2429368-ff8e-51a7-be93-d66b00d17c20
-- title:
--   Equality of the full encoded killed laws transfers the strict-stop path law
-- statement:
--   Apply the same measurable rational cut and readout to both path laws, and recover the exact original path and the genuine strictly stopped driver.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.actual_stopped_law_from_encoded_splice {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) (Q : Measure ξ)
    (V : Ω → Time → ℝ × ℝ) (hV : Measurable V) (Y : Ω → Time → ℝ × ℝ)
    (X : Time → ξ → ℝ) (ζ : ξ → Mass)
    (hX : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hG : Measurable (fun w : ξ => fun t : Time => encodeKilled (Killing.atLifetime X ζ t w)))
    (hLaw : P.map V = Q.map (fun w t => encodeKilled (Killing.atLifetime X ζ t w)))
    (hY : ∀ᵐ w ∂P,
      let L := sInf {t : Mass | t ≠ ⊤ ∧ ((V w t.toNNReal).2 ≠ 0 ∨ (V w t.toNNReal).1 < 0)}
      (∀ (t : Time) (a : Mass), ((V w t).2 ≠ 0 ∨ (V w t).1 < 0) → (t : Mass) < a →
        ∃ q : ℚ, (Real.toNNReal (q : ℝ) : Mass) < a ∧
          ((V w (Real.toNNReal (q : ℝ))).2 ≠ 0 ∨ (V w (Real.toNNReal (q : ℝ))).1 < 0)) ∧
      (∀ t : Time, Y w t = if (t : Mass) < L then V w t else (0,1))) :
    P.map Y = Q.map (fun w t => encodeKilled
      (Killing.atLifetime X (Killing.firstLifetime (Levy.firstStrictNegative X) ζ) t w)) := by sorry
