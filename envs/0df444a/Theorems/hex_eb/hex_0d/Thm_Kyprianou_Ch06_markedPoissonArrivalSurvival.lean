-- Prove2me | Theorems.hex_eb.hex_0d.Thm_Kyprianou_Ch06_markedPoissonArrivalSurvival
-- name    : Kyprianou.Ch06.markedPoissonArrivalSurvival
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-16T07:41:48.106289+00:00
-- url     : https://prove2.me/theorems/eb0d3a01-b37a-4af1-bb95-dab7669b2563
-- title:
--   Lemma 6.18 atomic obligation: markedPoissonArrivalSurvival
-- statement:
--   A separately provable source-exact portion of Chapter 6 Lemma 6.18, retaining its entire original marked Poisson model, event definitions and hypotheses.

import Mathlib
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.markedPoissonArrivalSurvival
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
    (∀ t : NNReal,
      P {omega | (t : WithTop NNReal) < sigma omega} =
        ENNReal.ofReal
          (Real.exp (-((n A).toReal * (t : Real))))) := by sorry
