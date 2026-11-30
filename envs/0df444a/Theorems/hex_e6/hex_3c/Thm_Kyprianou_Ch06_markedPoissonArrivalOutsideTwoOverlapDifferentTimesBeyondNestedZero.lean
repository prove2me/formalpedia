-- Prove2me | Theorems.hex_e6.hex_3c.Thm_Kyprianou_Ch06_markedPoissonArrivalOutsideTwoOverlapDifferentTimesBeyondNestedZero
-- name    : Kyprianou.Ch06.markedPoissonArrivalOutsideTwoOverlapDifferentTimesBeyondNestedZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-16T21:03:53.594223+00:00
-- url     : https://prove2.me/theorems/e63cd16a-ba1f-4964-94a4-110b1b84b94b
-- title:
--   First A-arrival independent of two overlapping outside counts at genuinely different times
-- statement:
--   For the original Chapter 6 marked Poisson process, first A-arrival survival is independent of the two-coordinate outside-A count cylinder when observation times differ, mark sets overlap and observations are distinct, beyond the independently proved nested zero-count cases. All original stochastic, mark-measurability and finite-intensity conditions, arbitrary counts, and all genuinely different observation times are preserved. Equal-time counts, including nonzero overlapping counts, are handled by an independently proved exact source-equivalent theorem.

import Mathlib
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.markedPoissonArrivalOutsideTwoOverlapDifferentTimesBeyondNestedZero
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
    (∀ (times : Fin 2 → NNReal)
      (B : Fin 2 → Set E) (counts : Fin 2 → Nat) (t : NNReal),
      ¬ Disjoint (B 0) (B 1) →
      ¬ (B 0 = B 1 ∧ times 0 = times 1) →
      ¬ (counts 0 = 0 ∧ counts 1 = 0 ∧
         ((B 0 ⊆ B 1 ∧ times 0 ≤ times 1) ∨
          (B 1 ⊆ B 0 ∧ times 1 ≤ times 0))) →
      times 0 ≠ times 1 →
      (∀ i, MeasurableSet (B i) ∧ B i ⊆ Aᶜ ∧ n (B i) < ⊤) →
        P {omega | (t : WithTop NNReal) < sigma omega ∧
          (∀ i : Fin 2, N omega (times i) (B i) = counts i)} =
          P {omega | (t : WithTop NNReal) < sigma omega} *
            P {omega |
              ∀ i : Fin 2, N omega (times i) (B i) = counts i}) := by sorry
