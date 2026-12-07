-- Prove2me | Theorems.hex_de.hex_37.Thm_Kyprianou_Ch10_LampertiRepair_strict_occupation_inverse_at_flat_or_infinite_endpoint
-- name    : Kyprianou.Ch10.LampertiRepair.strict_occupation_inverse_at_flat_or_infinite_endpoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:19:35.80798+00:00
-- url     : https://prove2.me/theorems/de3789a2-d834-56ab-a8c3-c106c289e6a2
-- title:
--   The strict occupation inverse treats flat absorption and infinite killing differently
-- statement:
--   Strictly below the boundary occupation the right-continuous clock recovers the level. At and above that level, a flat clock never crosses, while an immediately infinite post-boundary clock has inverse equal to the boundary.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.strict_occupation_inverse_at_flat_or_infinite_endpoint
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (b : Time) (a : Time)
    (hRight : ∀ t < b, ContinuousWithinAt (Clock.occupation Y w) (Ici t) t)
    :
    let A := Clock.occupation Y w
    let θ := Clock.inverse A (a : Mass)
    ((a : Mass) < A b → θ < (b : Mass) ∧ A θ.toNNReal = (a : Mass)) ∧
    (A b ≤ (a : Mass) →
      ((∀ t ≥ b, A t = A b) → θ = ⊤) ∧
      ((∀ t > b, A t = ⊤) → θ = (b : Mass))) := by sorry
