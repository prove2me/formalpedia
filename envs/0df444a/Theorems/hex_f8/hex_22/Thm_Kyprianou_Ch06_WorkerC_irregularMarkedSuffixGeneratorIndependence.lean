-- Prove2me | Theorems.hex_f8.hex_22.Thm_Kyprianou_Ch06_WorkerC_irregularMarkedSuffixGeneratorIndependence
-- name    : Kyprianou.Ch06.WorkerC.irregularMarkedSuffixGeneratorIndependence
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T00:58:14.299+00:00
-- url     : https://prove2.me/theorems/f8226740-bc1f-51a2-8591-0ac25251eb43
-- title:
--   Generator suffix independence for independently marked exponential product
-- statement:
--   For the independently marked exponential product, generator cylinder events depending only on the base path and the first j+1 marks are independent of any finite family of later shifted marks. This isolates the suffix j+1+i independence needed for the irregular marked local-time extension.
-- source:
--   Kyprianou (2006) Chapter 6 Theorem 6.7 irregular branch; product independence from WorkerC2.completeProductMarkExtension plus finite-dimensional IID splitting (advisory parts part08/part17/part27 validated).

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

theorem Kyprianou.Ch06.WorkerC.irregularMarkedSuffixGeneratorIndependence
    {Omega OmegaExt : Type} [MeasurableSpace Omega] [MeasurableSpace OmegaExt]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Q : Measure OmegaExt) [IsProbabilityMeasure Q]
    (pi : OmegaExt → Omega)
    (hpi_map : Measure.map pi Q = P)
    (marks : Nat → OmegaExt → NNReal)
    (hm : ∀ i, Measurable (marks i))
    (lam : Real)
    (hMarkPath : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} =
        P B * Q {z | ∀ i : Fin k, marks i z ∈ A i})
    (hIID : ∀ (k : Nat) (A : Fin k → Set NNReal),
      (∀ i, MeasurableSet (A i)) →
      Q {z | ∀ i : Fin k, marks i z ∈ A i} =
        ∏ i : Fin k, Q {z | marks i z ∈ A i})
    (j k : Nat)
    (B0 : Set Omega) (hB0 : MeasurableSet B0)
    (C : Fin (j + 1) → Set NNReal) (hC : ∀ i, MeasurableSet (C i))
    (A : Fin k → Set NNReal) (hA : ∀ i, MeasurableSet (A i)) :
    Q {z : OmegaExt | pi z ∈ B0 ∧ (∀ i : Fin (j + 1), marks (i : Nat) z ∈ C i) ∧
        (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i)} =
      Q {z : OmegaExt | pi z ∈ B0 ∧ (∀ i : Fin (j + 1), marks (i : Nat) z ∈ C i)} *
        ∏ i : Fin k, Q {z : OmegaExt | marks (i : Nat) z ∈ A i} := by sorry
