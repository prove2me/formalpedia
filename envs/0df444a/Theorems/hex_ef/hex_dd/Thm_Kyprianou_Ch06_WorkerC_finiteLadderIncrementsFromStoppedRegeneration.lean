-- Prove2me | Theorems.hex_ef.hex_dd.Thm_Kyprianou_Ch06_WorkerC_finiteLadderIncrementsFromStoppedRegeneration
-- name    : Kyprianou.Ch06.WorkerC.finiteLadderIncrementsFromStoppedRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:27:54.572674+00:00
-- url     : https://prove2.me/theorems/efdd7dae-c701-5ded-8d98-b5e83ef09b15
-- title:
--   Bivariate ordered increment product from one-step past factorisation
-- statement:
--   For a bivariate process adapted to an increasing family of sigma algebras, one-step independence of increments from the past implies the product law for all finite ordered increment cylinders, including an initial past event.
-- source:
--   Kyprianou (2006), Theorem 6.10; general finite-prefix factorisation.

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Algebra.BigOperators.Fin
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.finiteLadderIncrementsFromStoppedRegeneration
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hF : Monotone F)
    (X : NNReal → Omega → NNReal × NNReal)
    (hAdapt : ∀ t : NNReal, @Measurable Omega (NNReal × NNReal) (F t) inferInstance (X t))
    (hOne : ∀ (s t : NNReal), s ≤ t → ∀ (A : Set Omega), MeasurableSet[F s] A →
      ∀ (C : Set (NNReal × NNReal)), MeasurableSet C →
      P (A ∩ {w | X t w - X s w ∈ C}) =
        P A * P {w | X t w - X s w ∈ C})
    (s : NNReal) (A : Set Omega) (hA : MeasurableSet[F s] A)
    (t : ℕ → NNReal) (ht : Monotone t) (hst : s ≤ t 0)
    (C : ℕ → Set (NNReal × NNReal)) (hC : ∀ i, MeasurableSet (C i)) (n : ℕ) :
    P (A ∩ {w | ∀ i : ℕ, i < n → X (t (i+1)) w - X (t i) w ∈ C i}) =
      P A * ∏ i ∈ Finset.range n, P {w | X (t (i+1)) w - X (t i) w ∈ C i} := by
  sorry
