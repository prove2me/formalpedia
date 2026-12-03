-- Prove2me | Theorems.hex_f9.hex_e8.Thm_Kyprianou_Ch06_WorkerC_irregularMarkedLocalTimeExtension
-- name    : Kyprianou.Ch06.WorkerC.irregularMarkedLocalTimeExtension
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:38:22.44034+00:00
-- url     : https://prove2.me/theorems/f9e8133c-2ea4-5f5d-b09f-77811f3f1336
-- title:
--   Construction of the progressively revealed independent exponential marked local-time extension
-- statement:
--   Construction of the progressively revealed independent exponential marked local-time extension
-- source:
--   Kyprianou (2006), Chapter 6, Theorems 6.7–6.10 and Corollary 6.11

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.irregularMarkedLocalTimeExtension
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    ((IsIrregularFor P X 0 (Set.Ici 0)) →
      ∀ lambda : Real, 0 < lambda →
        ∃ (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt),
          letI : MeasurableSpace OmegaExt := mExt
          ∃ (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
            (marks : Nat → OmegaExt → NNReal)
            (Fext : NNReal → MeasurableSpace OmegaExt)
            (n : NNReal → Omega → Nat)
            (L : NNReal → OmegaExt → NNReal),
            IsProbabilityMeasure Q ∧ Measurable pi ∧ Measure.map pi Q = P ∧
            (∀ i, Measurable (marks i)) ∧
            IsFiltration Fext ∧ IsRightContinuousFiltration Fext ∧
            (∀ (t : NNReal) (B : Set OmegaExt), Q B = 0 →
              @MeasurableSet OmegaExt (Fext t) B) ∧
            (∀ (t : NNReal) (B : Set Omega), @MeasurableSet Omega (F t) B →
              @MeasurableSet OmegaExt (Fext t) (pi ⁻¹' B)) ∧
            (∀ t, @Measurable Omega Nat (F t) inferInstance (n t)) ∧
            (∀ᵐ z ∂Q, ∀ t : NNReal,
              L t z = ∑ i ∈ Finset.range (n t (pi z) + 1), marks i z) ∧
            (∀ᵐ omega ∂P, ∀ t : NNReal,
              Set.Finite {s : NNReal | 0 < s ∧ s ≤ t ∧
                X s omega = runningMaximum X s omega}) ∧
            (∀ᵐ omega ∂P, ∀ t : NNReal,
              n t omega = ({s : NNReal | 0 < s ∧ s ≤ t ∧
                X s omega = runningMaximum X s omega}).ncard) ∧
            (∀ (i : Nat) (t : NNReal),
              Q {z | t < marks i z} =
                ENNReal.ofReal (Real.exp (-lambda * (t : Real)))) ∧
            (∀ (k : Nat) (A : Fin k → Set NNReal),
              (∀ i, MeasurableSet (A i)) →
              Q {z | ∀ i : Fin k, marks i z ∈ A i} =
                ∏ i : Fin k, Q {z | marks i z ∈ A i}) ∧
            (∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega),
              (∀ i, MeasurableSet (A i)) → MeasurableSet B →
              Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} =
                P B * Q {z | ∀ i : Fin k, marks i z ∈ A i}) ∧
            (∀ (t : NNReal) (i : Nat) (A : Set NNReal), MeasurableSet A →
              @MeasurableSet OmegaExt (Fext t)
                {z | i ≤ n t (pi z) ∧ marks i z ∈ A}) ∧
            (∀ (t : NNReal) (j k : Nat) (A : Fin k → Set NNReal)
              (B : Set OmegaExt), (∀ i, MeasurableSet (A i)) →
              @MeasurableSet OmegaExt (Fext t) B →
              Q {z | z ∈ B ∧ n t (pi z) = j ∧
                (∀ i : Fin k, marks (j + 1 + i) z ∈ A i)} =
                Q {z | z ∈ B ∧ n t (pi z) = j} *
                  ∏ i : Fin k, Q {z | marks i z ∈ A i}) ∧
            (∀ (t : NNReal) (k : Nat) (times : Fin k → NNReal)
              (A : Fin k → Set Real) (B : Set OmegaExt),
              (∀ i, MeasurableSet (A i)) → @MeasurableSet OmegaExt (Fext t) B →
              Q {z | z ∈ B ∧ (∀ i : Fin k,
                X (t + times i) (pi z) - X t (pi z) ∈ A i)} =
                Q B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) ∧
            IsAdmissibleLocalTimeAtMaximum Q Fext
              (fun t z => X t (pi z)) L) := by
  sorry
