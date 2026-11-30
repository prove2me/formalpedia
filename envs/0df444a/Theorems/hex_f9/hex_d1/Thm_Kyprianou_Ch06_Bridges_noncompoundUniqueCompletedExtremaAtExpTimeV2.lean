-- Prove2me | Theorems.hex_f9.hex_d1.Thm_Kyprianou_Ch06_Bridges_noncompoundUniqueCompletedExtremaAtExpTimeV2
-- name    : Kyprianou.Ch06.Bridges.noncompoundUniqueCompletedExtremaAtExpTimeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:32:24.683072+00:00
-- url     : https://prove2.me/theorems/f9d1b26f-6205-55e9-b306-3d2390e383e4
-- title:
--   Uniqueness of completed extrema at exponential time
-- statement:
--   For a non-compound-Poisson real Lévy process at an independent exponential horizon, the completed maximum and minimum epochs are almost surely unique, including extrema approached through left limits. This is the uniqueness assertion preceding Theorem 6.16.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.16 and preceding discussion

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.noncompoundUniqueCompletedExtremaAtExpTimeV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (e : Omega → NNReal) (p : Real)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown :
      IsAdmissibleLocalTimeAtMaximum P F
        (fun t omega => -X t omega) Ldown)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hExpIndependent : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {omega | e omega ∈ B ∧
        (∀ i : Fin m, X (times i) omega ∈ A i)} =
        P {omega | e omega ∈ B} *
        P {omega | ∀ i : Fin m, X (times i) omega ∈ A i}) :
    ∀ᵐ w ∂P,
      Set.Subsingleton {r : NNReal | r ≤ e w ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
          |(u : Real) - (r : Real)| < eps ∧
          runningMaximum X (e w) w - eps < X u w} ∧
      Set.Subsingleton {r : NNReal | r ≤ e w ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
          |(u : Real) - (r : Real)| < eps ∧
          runningMaximum (fun t w => -X t w) (e w) w - eps < -X u w} := by
  sorry
