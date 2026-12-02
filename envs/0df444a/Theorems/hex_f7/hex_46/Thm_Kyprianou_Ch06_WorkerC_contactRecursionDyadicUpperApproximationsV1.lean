-- Prove2me | Theorems.hex_f7.hex_46.Thm_Kyprianou_Ch06_WorkerC_contactRecursionDyadicUpperApproximationsV1
-- name    : Kyprianou.Ch06.WorkerC.contactRecursionDyadicUpperApproximationsV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T05:19:01.003883+00:00
-- url     : https://prove2.me/theorems/f7466b29-3b06-5ea5-9a4d-5e281e77a3e9
-- title:
--   Dyadic upper stopping approximations for a contact stopping time
-- statement:
--   Every stopping time admits decreasing discrete dyadic upper stopping approximations converging to it on finite values, preserving stopped measurability on atoms.
-- source:
--   Kyprianou Ch06 irregular branch: dyadic ceiling sInf gives discrete stopping upper approximations for strong-Markov liminf cover; uses filtration monotonicity and dyadic density, plus stopped nesting. Repair: NNReal coercion for 1/(k+1).

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.contactRecursionDyadicUpperApproximationsV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F)
    (T : Omega → WithTop NNReal)
    (hT : IsStopTime F T) :
    ∃ (S : Nat → Omega → WithTop NNReal), (∀ m : Nat, IsStopTime F (S m)) ∧ (∀ w : Omega, ∀ m : Nat, T w ≤ S m w) ∧ (∀ w : Omega, ∀ m : Nat, S (m + 1) w ≤ S m w) ∧ (∀ w : Omega, T w ≠ ⊤ → ∀ k : Nat, ∃ M : Nat, ∀ m : Nat, M ≤ m → S m w ≤ T w + ((1 / ((k : NNReal) + 1) : NNReal) : WithTop NNReal)) ∧ (∀ (m : Nat) (B : Set Omega), @MeasurableSet Omega (InformationAtStop F T) B → ∀ d : NNReal, @MeasurableSet Omega (F d) (B ∩ {w | S m w = (d : WithTop NNReal)})) := by
  sorry
