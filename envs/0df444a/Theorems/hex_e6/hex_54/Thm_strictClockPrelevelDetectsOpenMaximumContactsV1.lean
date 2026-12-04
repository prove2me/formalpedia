-- Prove2me | Theorems.hex_e6.hex_54.Thm_strictClockPrelevelDetectsOpenMaximumContactsV1
-- name    : strictClockPrelevelDetectsOpenMaximumContactsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T23:47:46.669485+00:00
-- url     : https://prove2.me/theorems/e654d48e-3d09-5a6f-9e18-7d98c096a7e9
-- title:
--   Clock prelevel detects intervening open-interval maximum contacts
-- statement:
--   For a nondecreasing clock whose Stieltjes support is the closure of the maximum contacts, the chronological left clock level at positive t exceeds the clock at a<t exactly when a maximum contact lies in the open interval (a,t).
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem strictClockPrelevelDetectsOpenMaximumContactsV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (w : Ω) (t : NNReal) (ht : 0 < t) (hm : Monotone (fun u => L u w))
    (hSupport : HasLocalTimeSupportAtMaximum X L w) :
    let s := sSup ((fun u => L u w) '' Iio t)
    s ≤ L t w ∧ (∀ a < t,
      L a w < s ↔ ∃ c : NNReal, a < c ∧ c < t ∧ X c w = runningMaximum X c w) := by sorry
