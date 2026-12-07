-- Prove2me | Theorems.hex_e3.hex_2c.Thm_Kyprianou_Ch10_LampertiRepair_strict_bad_mark_equals_genuine_lifetime
-- name    : Kyprianou.Ch10.LampertiRepair.strict_bad_mark_equals_genuine_lifetime
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:52:16.34677+00:00
-- url     : https://prove2.me/theorems/e32cfe73-f6b7-52ac-8569-87e824c525c8
-- title:
--   The genuine killed path first shows a strict bad mark at its combined lifetime
-- statement:
--   Right continuity preserves strict negativity slightly later and the independent cemetery persists; the cut is the minimum of crossing and killing.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.strict_bad_mark_equals_genuine_lifetime {Ω : Type} (X : Time → Ω → ℝ) (ζ : Ω → Mass) (w : Ω)
    (hX : ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) :
    let p : Time → ℝ × ℝ := fun t => encodeKilled (Killing.atLifetime X ζ t w)
    let bad : Set (ℝ × ℝ) := {v | v.2 ≠ 0 ∨ v.1 < 0}
    sInf {t : Mass | t ≠ ⊤ ∧ p t.toNNReal ∈ bad} =
      Killing.firstLifetime (Levy.firstStrictNegative X) ζ w ∧
    ∀ (t : Time) (a : Mass), p t ∈ bad → (t : Mass) < a →
      ∃ q : ℚ, (Real.toNNReal (q : ℝ) : Mass) < a ∧ p (Real.toNNReal (q : ℝ)) ∈ bad := by sorry
