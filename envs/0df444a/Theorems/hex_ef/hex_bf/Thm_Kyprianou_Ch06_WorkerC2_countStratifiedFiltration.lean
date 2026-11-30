-- Prove2me | Theorems.hex_ef.hex_bf.Thm_Kyprianou_Ch06_WorkerC2_countStratifiedFiltration
-- name    : Kyprianou.Ch06.WorkerC2.countStratifiedFiltration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:14:42.025711+00:00
-- url     : https://prove2.me/theorems/efbfc09c-33a5-5cd7-9953-28ce32af8956
-- title:
--   Count-stratified progressive filtration with adapted marked clock
-- statement:
--   Given nested complete information fields indexed by time and mark prefix, an adapted nondecreasing count defines a progressive filtration. At each count stratum its measurable events are measurable in the corresponding prefix field. It contains the initial field, reveals each observed mark and makes the partial mark sum adapted.
-- source:
--   Kyprianou (2006), Theorem 6.7(ii), progressive exponential marking.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC2.countStratifiedFiltration {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) (H : NNReal → Nat → MeasurableSpace Omega)
    (N : NNReal → Omega → Nat) (M : Nat → Omega → NNReal)
    (hH : ∀ j, Monotone (fun t => H t j))
    (hJ : ∀ t, Monotone (H t)) (hHm : ∀ t j, H t j ≤ m)
    (hNull : ∀ t j A, P A = 0 → MeasurableSet[H t j] A)
    (hN : ∀ t j, Measurable[H t j] (N t))
    (hMono : ∀ w, Monotone (fun t => N t w))
    (hM : ∀ t j i, i ≤ j → Measurable[H t j] (M i)) :
    ∃ G : NNReal → MeasurableSpace Omega,
      IsFiltration G ∧
      (∀ t A, P A = 0 → MeasurableSet[G t] A) ∧
      (∀ t, H t 0 ≤ G t) ∧
      (∀ t i A, MeasurableSet A →
        MeasurableSet[G t] {w | i ≤ N t w ∧ M i w ∈ A}) ∧
      (∀ t, Measurable[G t]
        (fun w => ∑ i ∈ Finset.range (N t w+1), M i w)) ∧
      (∀ t B, MeasurableSet[G t] B → ∀ j,
        MeasurableSet[H t j] (B ∩ {w | N t w = j})) := by
  sorry
