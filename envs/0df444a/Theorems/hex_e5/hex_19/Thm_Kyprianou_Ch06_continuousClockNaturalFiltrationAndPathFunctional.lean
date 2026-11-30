-- Prove2me | Theorems.hex_e5.hex_19.Thm_Kyprianou_Ch06_continuousClockNaturalFiltrationAndPathFunctional
-- name    : Kyprianou.Ch06.continuousClockNaturalFiltrationAndPathFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:23:01.778136+00:00
-- url     : https://prove2.me/theorems/e519f776-4654-5a97-8dff-a7d55105f3de
-- title:
--   Continuous regenerative clock in the completed natural filtration and as a path functional
-- statement:
--   On a complete probability space an admissible continuous clock is adapted to the completed natural filtration of the normalised Lévy path, and each deterministic clock value agrees almost surely with a measurable functional of the entire original path.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_57.hex_3f.Thm_Kyprianou_Ch03_snlCommonVersionFiltrationFieldsV1
import Theorems.hex_15.hex_1f.Thm_Kyprianou_Ch06_WorkerC_delayedContactStopNatural
import Theorems.hex_02.hex_20.Thm_Kyprianou_Ch06_continuousClockObservableFromDelayedContacts
import Theorems.hex_91.hex_34.Thm_Kyprianou_Ch06_rawNNRealVersionAfterNullAugmentation
import Theorems.hex_04.hex_f0.Thm_FamousTheorems_doob_dynkin_lemma
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem continuousClockNaturalFiltrationAndPathFunctional {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    let Y : NNReal → Omega → ℝ := fun t w => if t = 0 then 0 else X t w
    ∃ G : Filtration NNReal m,
      Kyprianou.Ch03.IsCompletedNaturalFiltration P Y G ∧
      IsRightContinuousFiltration (fun t => G t) ∧
      (∀ t (A : Set Omega), P A = 0 → @MeasurableSet Omega (G t) A) ∧
      (∀ t, @Measurable Omega ℝ (G t) inferInstance (X t)) ∧
      (∀ t, @Measurable Omega NNReal (G t) inferInstance (L t)) ∧
      ∀ t, ∃ f : (NNReal → ℝ) → NNReal, Measurable f ∧
        ∀ᵐ w ∂P, L t w = f (fun u => X u w) := by
  sorry
end Kyprianou.Ch06
