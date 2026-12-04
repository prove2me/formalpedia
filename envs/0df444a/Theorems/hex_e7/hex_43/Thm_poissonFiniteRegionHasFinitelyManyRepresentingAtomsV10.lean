-- Prove2me | Theorems.hex_e7.hex_43.Thm_poissonFiniteRegionHasFinitelyManyRepresentingAtomsV10
-- name    : poissonFiniteRegionHasFinitelyManyRepresentingAtomsV10
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:28:05.549+00:00
-- url     : https://prove2.me/theorems/e7432276-a208-5331-8433-d5b3fcf7e7b5
-- title:
--   A finite-intensity region contains finitely many atoms of any pathwise point-set representation
-- statement:
--   For a Poisson counting measure and a fixed measurable finite-intensity region, almost surely every representation of the random measure by a sum of unit Dirac masses on a set has only finitely many representing atoms inside that region.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15; Chapter 2 Poisson point family construction

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.Count
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem poissonFiniteRegionHasFinitelyManyRepresentingAtomsV10
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Measure E)
    (N : Ω → Measure E) (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P m N)
    (U : Set E) (hU : MeasurableSet U) (hfin : m U ≠ ⊤) :
    ∀ᵐ w ∂P, ∀ A : Set E, N w = Measure.sum (fun a : A => Measure.dirac a.val) → (A ∩ U).Finite := by sorry
