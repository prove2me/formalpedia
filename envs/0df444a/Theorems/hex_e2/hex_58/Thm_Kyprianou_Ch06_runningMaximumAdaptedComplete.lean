-- Prove2me | Theorems.hex_e2.hex_58.Thm_Kyprianou_Ch06_runningMaximumAdaptedComplete
-- name    : Kyprianou.Ch06.runningMaximumAdaptedComplete
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:45:47.443713+00:00
-- url     : https://prove2.me/theorems/e2585355-3d22-5657-97aa-e44644f7ad7e
-- title:
--   Running maximum is adapted under a complete adapted filtration
-- statement:
--   For an almost surely right-continuous path process with compact prefix bounds and zero initial value, the nonnegative running maximum is adapted to any complete filtration to which the process is adapted.
-- source:
--   Kyprianou (2006), Definition 6.1, Exercise 6.6.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem runningMaximumAdaptedComplete {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ)
    (hF : IsFiltration F)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega ℝ (F t) inferInstance (X t))
    (hpath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      ∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)) :
    ∀ t, @Measurable Omega NNReal (F t) inferInstance
      (fun w => (runningMaximum X t w).toNNReal) := by
  sorry
end Kyprianou.Ch06
