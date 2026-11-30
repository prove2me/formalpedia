-- Prove2me | Theorems.hex_e2.hex_ee.Thm_Kyprianou_Ch06_strictPassageStoppedStateInterface
-- name    : Kyprianou.Ch06.strictPassageStoppedStateInterface
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:55:13.363133+00:00
-- url     : https://prove2.me/theorems/e2ee7762-d7e7-5428-8730-3898d1a262ca
-- title:
--   Stopped state and fresh increment path product law at strict passage
-- statement:
--   On a complete space with a real Levy process starting pointwise at zero, the strict passage, stopped time and state, and future increments are measurable and their stopped product law holds.
-- source:
--   Kyprianou (2006), Exercise 6.7; Chapter 3 strong Markov property.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem strictPassageStoppedStateInterface {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hzero : ∀ w, X 0 w = 0) (x : ℝ) :
    let tau := firstEntranceTime X 0 (Ioi x)
    let U : Omega → NNReal × ℝ := fun w => ((tau w).untopD 0,
      if tau w = ⊤ then 0 else X ((tau w).untopD 0) w)
    let V : Omega → NNReal → ℝ := fun w u =>
      X ((tau w).untopD 0 + u) w - X ((tau w).untopD 0) w
    Measurable tau ∧ Measurable U ∧ Measurable V ∧
    let m := P.restrict {w | tau w ≠ ⊤}
    Measure.map (fun w => (U w,V w)) m =
      (Measure.map U m).prod (Measure.map (fun w t => X t w) P) := by
  sorry
end Kyprianou.Ch06
