-- Prove2me | Theorems.hex_fd.hex_69.Thm_markedClockRawFiltration
-- name    : markedClockRawFiltration
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T21:22:24.01715+00:00
-- url     : https://prove2.me/theorems/fd6966fb-3daf-5330-9142-119ceb93a22b
-- title:
--   markedClockRawFiltration
-- statement:
--   Automatically extracted helper theorem markedClockRawFiltration from oversized parent candidate 89e40ecb82d0bdaf8db895d5e11319552dddcb8fe580c6f1ec2fbf98536a30c0.
-- source:
--   candidate-decomposition:fff58e25-fcf8-5962-a79c-442ac80fb9a8:89e40ecb82d0bdaf8db895d5e11319552dddcb8fe580c6f1ec2fbf98536a30c0

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

open Kyprianou.Ch06
theorem markedClockRawFiltration
    {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega)
    (hFil : IsFiltration F)
    (Nmono : NNReal → Omega → Nat)
    (hNmeas : ∀ t, @Measurable Omega Nat (F t) inferInstance (Nmono t))
    (hNmono : ∀ w, Monotone (fun t => Nmono t w))
    (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt)
    (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
    (marks : Nat → OmegaExt → NNReal)
    (hQcomp : Q.IsComplete) (hpi_meas : Measurable pi)
    (hm_meas : ∀ i, Measurable (marks i)) :
    ∃ G : NNReal → MeasurableSpace OmegaExt,
    IsFiltration G ∧
    (∀ (t : NNReal) (B : Set OmegaExt), Q B = 0 → @MeasurableSet OmegaExt (G t) B) ∧
    (∀ t, ((MeasurableSpace.comap pi (F t) ⊔
      ⨆ (i : Nat) (_ : i ≤ 0), MeasurableSpace.comap (marks i) inferInstance) ⊔
      MeasurableSpace.generateFrom {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N}) ≤ G t) ∧
    (∀ (t : NNReal) (i : Nat) (A : Set NNReal), MeasurableSet A → @MeasurableSet OmegaExt (G t)
      {z | i ≤ Nmono t (pi z) ∧ marks i z ∈ A}) ∧
    (∀ (t : NNReal), @Measurable OmegaExt NNReal (G t) inferInstance
      (fun z => ∑ i ∈ Finset.range (Nmono t (pi z) + 1), marks i z)) ∧
    (∀ (t : NNReal) (B : Set OmegaExt), @MeasurableSet OmegaExt (G t) B → ∀ j : Nat,
      @MeasurableSet OmegaExt
        ((MeasurableSpace.comap pi (F t) ⊔
        ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ⊔
        MeasurableSpace.generateFrom {A : Set OmegaExt | ∃ N : Set OmegaExt, MeasurableSet N ∧ Q N = 0 ∧ A ⊆ N})
        (B ∩ {z | Nmono t (pi z) = j})) := by sorry
