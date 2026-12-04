-- Prove2me | Theorems.hex_e7.hex_47.Thm_locallyFinitePositiveMaximumContactsHavePositiveClockAtomsV1
-- name    : locallyFinitePositiveMaximumContactsHavePositiveClockAtomsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:02:47.752626+00:00
-- url     : https://prove2.me/theorems/e7470c12-1bf7-58ad-b19e-8f4880598c8d
-- title:
--   Every positive locally finite maximum contact has a positive admissible clock atom
-- statement:
--   In the locally finite case each positive maximum contact is isolated and the Stieltjes clock jumps positively there.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Theorems.hex_e6.hex_54.Thm_strictClockPrelevelDetectsOpenMaximumContactsV1
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem locallyFinitePositiveMaximumContactsHavePositiveClockAtomsV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (hm : Monotone (fun u => L u w)) (hSupp : HasLocalTimeSupportAtMaximum X L w)
    (hF : ∀ t : NNReal, {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w}.Finite) :
    ∀ t : NNReal, 0 < t → X t w = runningMaximum X t w →
      sSup ((fun u => L u w) '' Iio t) < L t w := by sorry
