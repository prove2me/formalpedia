-- Prove2me | Theorems.hex_e5.hex_2d.Thm_Kyprianou_Ch10_LampertiRepair_strict_interior_positive_from_immediate_shifted_entry
-- name    : Kyprianou.Ch10.LampertiRepair.strict_interior_positive_from_immediate_shifted_entry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T19:20:01.905395+00:00
-- url     : https://prove2.me/theorems/e52d4eb1-8195-59fb-b3c9-b4ab265ddcb3
-- title:
--   Immediate shifted negative entry forces positive interior clock state
-- statement:
--   Before the original strict negative entry, a zero state would force immediate strict negative entry under the actual conditional future law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.strict_interior_positive_from_immediate_shifted_entry {Ω : Type} [MeasurableSpace Ω] (X : Time → Ω → ℝ)
    (P : Measure Ω) (Q : Measure (Time → ℝ)) [IsProbabilityMeasure Q]
    (θ : Ω → Mass) (c : (Time → ℝ) → Mass) (hc : Measurable c)
    (hC : ∀ p : Time → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
      c p = Levy.firstStrictNegative (fun t (_ : Unit) => p t) ())
    (hR : ∀ w a r, ContinuousWithinAt (fun t => X (a+t) w) (Ici r) r)
    (hShift : ∀ (w : Ω) (a : Time), (∀ r < a, 0 ≤ X r w) →
      Levy.firstStrictNegative X w =
        (a : Mass) + Levy.firstStrictNegative (fun t => X (a+t)) w)
    (hGood : ∀ᵐ p ∂Q, c (fun t => -(p t)) = 0)
    (hFact :
      let A := {w | θ w < Levy.firstStrictNegative X w ∧ X (θ w).toNNReal w = 0}
      let V := fun w t => X (θ w).toNNReal w - X ((θ w).toNNReal+t) w
      ∀ C : Set (Time → ℝ), MeasurableSet C → P (A ∩ V ⁻¹' C) = P A * Q C) :
    ∀ᵐ w ∂P, θ w < Levy.firstStrictNegative X w → 0 < X (θ w).toNNReal w := by
  sorry
