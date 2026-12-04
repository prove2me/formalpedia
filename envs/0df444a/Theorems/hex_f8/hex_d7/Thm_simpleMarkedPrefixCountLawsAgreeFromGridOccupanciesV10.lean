-- Prove2me | Theorems.hex_f8.hex_d7.Thm_simpleMarkedPrefixCountLawsAgreeFromGridOccupanciesV10
-- name    : simpleMarkedPrefixCountLawsAgreeFromGridOccupanciesV10
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:22:39.070345+00:00
-- url     : https://prove2.me/theorems/f8d73f7c-b399-5166-b288-c877178ccf96
-- title:
--   Joint prefix count laws from equal-grid occupancies
-- statement:
--   For simple marked point configurations locally finite on the chosen mark tests, equality of the finite Boolean occupancy arrays on each uniform mesh implies equality of all simultaneous right-closed prefix count laws. The deterministic decoder counts occupied cells and recovers every coordinate eventually almost surely.
-- source:
--   Kyprianou Chapter 6 Theorem 6.15

import Theorems.hex_a7.hex_74.Thm_commonLawsTransferThroughEventuallyExactMeshesV9
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Theorems.hex_b6.hex_bb.Thm_finiteGridPrefixSelectionEventuallyExactV9
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Theorems.hex_0f.hex_98.Thm_simplePointSetEventuallySeparatedByMeshV9
open Set
open scoped NNReal
set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open MeasureTheory Set Filter
open scoped ENNReal
open MeasureTheory Set Filter Topology

theorem simpleMarkedPrefixCountLawsAgreeFromGridOccupanciesV10
    {Ω Ω' E J : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [Finite J]
    (P : Measure Ω) (P' : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure P']
    (X : Ω → Measure (NNReal × E)) (Y : Ω' → Measure (NNReal × E))
    (hX : Measurable X) (hY : Measurable Y)
    (H : NNReal) (t : J → NNReal) (ht : ∀ j, t j ≤ H)
    (B : J → Set E) (hB : ∀ j, MeasurableSet (B j))
    (hSX : ∀ᵐ w ∂P, ∀ j, ∃ A : Set (NNReal × E), Set.InjOn Prod.fst A ∧
      (A ∩ (Ioc 0 H ×ˢ B j)).Finite ∧ X w = Measure.sum (fun a : A => Measure.dirac a.val))
    (hSY : ∀ᵐ w ∂P', ∀ j, ∃ A : Set (NNReal × E), Set.InjOn Prod.fst A ∧
      (A ∩ (Ioc 0 H ×ˢ B j)).Finite ∧ Y w = Measure.sum (fun a : A => Measure.dirac a.val)) :
    let d (n : Nat) := H / ((n:NNReal)+1)
    let cell (n : Nat) (i : Fin (n+1)) :=
      Ioc ((i.val:NNReal)*d n) (((i.val+1:Nat):NNReal)*d n)
    (∀ n, Measure.map (fun w (a : Fin (n+1) × J) => decide (X w (cell n a.1 ×ˢ B a.2) ≠ 0)) P =
      Measure.map (fun w (a : Fin (n+1) × J) => decide (Y w (cell n a.1 ×ˢ B a.2) ≠ 0)) P') →
    Measure.map (fun w j => X w (Ioc 0 (t j) ×ˢ B j)) P =
      Measure.map (fun w j => Y w (Ioc 0 (t j) ×ˢ B j)) P' := by sorry
