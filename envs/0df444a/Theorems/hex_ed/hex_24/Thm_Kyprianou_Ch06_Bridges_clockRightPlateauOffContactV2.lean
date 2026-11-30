-- Prove2me | Theorems.hex_ed.hex_24.Thm_Kyprianou_Ch06_Bridges_clockRightPlateauOffContactV2
-- name    : Kyprianou.Ch06.Bridges.clockRightPlateauOffContactV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:28:41.127548+00:00
-- url     : https://prove2.me/theorems/ed24860f-e74d-5a7c-9c9c-306d92425af4
-- title:
--   Supported local time is constant to the right off contact
-- statement:
--   Right continuity makes a strictly positive drawdown persist on a short right neighbourhood; the support condition forces the clock to be constant over a shorter interval.
-- source:
--   Kyprianou (2006), Chapter 6

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Away from a maximum contact, a right-continuous compactly bounded
path has a right neighbourhood with constant supported local time. -/
theorem Kyprianou.Ch06.Bridges.clockRightPlateauOffContactV2 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (t : NNReal)
    (hRC : ∀ r, ContinuousWithinAt (fun u => X u w) (Ici r) r)
    (hb : ∀ r, BddAbove ((fun u : NNReal => X u w) '' Icc 0 r))
    (hm : Monotone (fun u => L u w))
    (hL : HasLocalTimeSupportAtMaximum X L w)
    (hn : X t w ≠ runningMaximum X t w) :
    ∃ u : NNReal, t < u ∧ L u w = L t w := by
  sorry
