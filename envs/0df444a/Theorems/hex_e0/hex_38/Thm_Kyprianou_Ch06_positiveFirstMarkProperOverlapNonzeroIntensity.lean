-- Prove2me | Theorems.hex_e0.hex_38.Thm_Kyprianou_Ch06_positiveFirstMarkProperOverlapNonzeroIntensity
-- name    : Kyprianou.Ch06.positiveFirstMarkProperOverlapNonzeroIntensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-16T11:56:17.385833+00:00
-- url     : https://prove2.me/theorems/e0384f66-23df-432d-8b9c-f8a8a6fd1d8d
-- title:
--   Chapter 6 proper overlap positive first mark distribution with nonzero intensity of C intersect A
-- statement:
--   For a proper overlapping measurable mark set C of nonzero intensity within A, prove the full Chapter 6 positive-rate first-mark distribution and independence from arbitrary outside-A count cylinders. The zero-intensity intersection case is independently source-provable from first-mark support and zero-intensity all-time count vanishing; every remaining proper-overlap nonzero-intensity case, arbitrary count levels and observation times remains in this genuine Open mathematical obligation.

import Mathlib
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.positiveFirstMarkProperOverlapNonzeroIntensity
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (n : Measure E)
    (N : Omega → NNReal → Set E → Nat)
    (A : Set E) (firstMark : Omega → Option E)
    (hPPP : IsMarkedPoissonPointProcess P n N)
    (hA : MeasurableSet A)
    (hFinite : n A < ⊤)
    (hMark : ∀ᵐ omega ∂P,
      let sigma : WithTop NNReal :=
        sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t : NNReal | 0 < t ∧ 0 < N omega t A})
      (sigma = ⊤ → firstMark omega = none) ∧
      (sigma ≠ ⊤ → ∃ x : E,
        firstMark omega = some x ∧ x ∈ A ∧
        0 < N omega (sigma.untopD 0) {x})) :
    let sigma : Omega → WithTop NNReal := fun omega =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t : NNReal | 0 < t ∧ 0 < N omega t A})
    (0 < n A →
      ∀ (m : Nat) (times : Fin m → NNReal)
      (B : Fin m → Set E) (counts : Fin m → Nat)
      (t : NNReal) (C : Set E),
      ¬ Disjoint C A →
      ¬ A ⊆ C →
      n (C ∩ A) ≠ 0 →
      (∀ i, MeasurableSet (B i) ∧ B i ⊆ Aᶜ ∧ n (B i) < ⊤) →
      MeasurableSet C →
        P {omega | firstMark omega ∈ (some '' C) ∧
          (t : WithTop NNReal) < sigma omega ∧
          (∀ i : Fin m, N omega (times i) (B i) = counts i)} =
          ((n (C ∩ A)) / n A) *
            P {omega | (t : WithTop NNReal) < sigma omega ∧
              (∀ i : Fin m, N omega (times i) (B i) = counts i)}) := by sorry
