-- Prove2me | Theorems.hex_ff.hex_f5.Thm_Kyprianou_Ch06_WorkerC2_markedClockProgressiveDeterministicJointLawV2
-- name    : Kyprianou.Ch06.WorkerC2.markedClockProgressiveDeterministicJointLawV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T19:34:41.136437+00:00
-- url     : https://prove2.me/theorems/fff58e25-fcf8-5962-a79c-442ac80fb9a8
-- title:
--   Kyprianou.Ch06.WorkerC2.markedClockProgressiveDeterministicJointLawV2
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch06.WorkerC2.markedClockProgressiveDeterministicJointLawV2 from oversized parent candidate 047de2961526cd43612334916199c9169215d0ca02fb41513aee522ddc23d85d.
-- source:
--   candidate-decomposition:82ace20b-c193-5fe7-8395-3ee57270ef55:047de2961526cd43612334916199c9169215d0ca02fb41513aee522ddc23d85d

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
open Set

theorem Kyprianou.Ch06.WorkerC2.markedClockProgressiveDeterministicJointLawV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega), (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B → P {omega | omega ∈ B ∧ (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0))
    (lam : Real) (hl : 0 < lam)
    (Nmono : NNReal → Omega → Nat)
    (hNmeas : ∀ t, @Measurable Omega Nat (F t) inferInstance (Nmono t))
    (hNmono : ∀ w, Monotone (fun t => Nmono t w))
    (hNae : ∀ᵐ w ∂P, ∀ t : NNReal, Nmono t w = ((MaximumContactTimes X w) ∩ Set.Ioc 0 t).ncard)
    (hNloc : ∀ w t, ∀ᶠ u in nhdsWithin t (Set.Ici t), Nmono u w = Nmono t w)
    (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt)
    (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
    (marks : Nat → OmegaExt → NNReal)
    (hQprob : IsProbabilityMeasure Q) (hQcomp : Q.IsComplete)
    (hpi_meas : Measurable pi) (hpi_map : Measure.map pi Q = P)
    (hm_meas : ∀ i, Measurable (marks i))
    (hExp : ∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} = ENNReal.ofReal (Real.exp (-lam * (t : Real))))
    (hIID : ∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) → Q {z | ∀ i : Fin k, marks i z ∈ A i} = ∏ i : Fin k, Q {z | marks i z ∈ A i})
    (hMarkPath : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega), (∀ i, MeasurableSet (A i)) → MeasurableSet B → Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} = P B * Q {z | ∀ i : Fin k, marks i z ∈ A i}) :
    ∃ Fext : NNReal → MeasurableSpace OmegaExt,
    IsFiltration Fext ∧ IsRightContinuousFiltration Fext ∧
    (∀ (t : NNReal) (B : Set OmegaExt), Q B = 0 → @MeasurableSet OmegaExt (Fext t) B) ∧
    (∀ (t : NNReal) (B : Set Omega), @MeasurableSet Omega (F t) B → @MeasurableSet OmegaExt (Fext t) (pi ⁻¹' B)) ∧
    (∀ (t : NNReal) (i : Nat) (A : Set NNReal), MeasurableSet A → @MeasurableSet OmegaExt (Fext t) {z | i ≤ Nmono t (pi z) ∧ marks i z ∈ A}) ∧
    (∀ (t : NNReal), @Measurable OmegaExt NNReal (Fext t) inferInstance
      (fun z => ∑ i ∈ Finset.range (Nmono t (pi z) + 1), marks i z)) ∧
      (∀ (t : NNReal) (j k : Nat) (A : Fin k → Set NNReal) (B : Set OmegaExt), (∀ i, MeasurableSet (A i)) → @MeasurableSet OmegaExt (Fext t) B → Q {z | z ∈ B ∧ Nmono t (pi z) = j ∧ (∀ i : Fin k, marks (j + 1 + i) z ∈ A i)} = Q {z | z ∈ B ∧ Nmono t (pi z) = j} * ∏ i : Fin k, Q {z | marks i z ∈ A i}) ∧
      (∀ (t : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set OmegaExt), (∀ i, MeasurableSet (A i)) → @MeasurableSet OmegaExt (Fext t) B → Q {z | z ∈ B ∧ (∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ A i)} = Q B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) ∧
    (∀ (t : NNReal) (j k m : Nat) (obs : Fin k → Set Real)
      (times : Fin k → NNReal) (A : Fin m → Set NNReal) (B : Set OmegaExt),
      (∀ i, MeasurableSet (obs i)) → (∀ i, MeasurableSet (A i)) →
      @MeasurableSet OmegaExt (Fext t) B →
      Q {z | z ∈ B ∧ Nmono t (pi z) = j ∧
        (∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ obs i) ∧
        (∀ i : Fin m, marks (j+1+i) z ∈ A i)} =
      Q {z | z ∈ B ∧ Nmono t (pi z) = j} *
        P {w | ∀ i : Fin k, X (times i) w ∈ obs i} *
        (∏ i : Fin m, Q {z | marks i z ∈ A i})) := by sorry
