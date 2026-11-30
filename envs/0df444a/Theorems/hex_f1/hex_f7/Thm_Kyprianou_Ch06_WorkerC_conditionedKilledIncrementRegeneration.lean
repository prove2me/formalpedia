-- Prove2me | Theorems.hex_f1.hex_f7.Thm_Kyprianou_Ch06_WorkerC_conditionedKilledIncrementRegeneration
-- name    : Kyprianou.Ch06.WorkerC.conditionedKilledIncrementRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:49:20.318377+00:00
-- url     : https://prove2.me/theorems/f1f751e2-9921-4735-b1de-ecc6aad270b7
-- title:
--   Conditioned killed bivariate increments regenerate on each finite survival horizon
-- statement:
--   For a killed bivariate process with the stopped-past survival and increment factorisation, conditioning on survival to a fixed horizon yields a probability measure with stationary independent increments up to that horizon. Each increment has its original surviving marginal law normalised by its survival probability.
-- source:
--   Kyprianou (2006), Theorem 6.10, independent killing representation.

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Data.ENNReal.Inv
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.conditionedKilledIncrementRegeneration {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (Y : NNReal → Omega → NNReal × NNReal)
    (S : NNReal → Set Omega)
    (hF : Monotone F) (hFm : ∀ t, F t ≤ m)
    (hY : ∀ t, @Measurable Omega (NNReal × NNReal) (F t) inferInstance (Y t))
    (hS : ∀ t, @MeasurableSet Omega (F t) (S t))
    (hAnti : Antitone S) (hPos : ∀ t, P (S t) ≠ 0)
    (hReg : ∀ s t : NNReal, ∀ D : Set Omega, @MeasurableSet Omega (F s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ S (s+t) ∩ {w | Y (s+t) w - Y s w ∈ B}) =
          P (D ∩ S s) * P (S t ∩ Y t ⁻¹' B))
    (H : NNReal) :
    let Q : Measure Omega := (P (S H))⁻¹ • P.restrict (S H)
    IsProbabilityMeasure Q ∧
      ∀ s t : NNReal, s+t ≤ H →
        ∀ D : Set Omega, @MeasurableSet Omega (F s) D →
        ∀ B : Set (NNReal × NNReal), MeasurableSet B →
          Q (D ∩ {w | Y (s+t) w - Y s w ∈ B}) =
            Q D * ((P (S t))⁻¹ * P (S t ∩ Y t ⁻¹' B)) := by
  sorry
