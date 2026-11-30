-- Prove2me | Theorems.hex_f4.hex_8f.Thm_GrothendieckBessel_countable_moment_measure_of_finite_satisfiable
-- name    : GrothendieckBessel.countable_moment_measure_of_finite_satisfiable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:44:00.586773+00:00
-- url     : https://prove2.me/theorems/f48ff945-f704-5f7c-ace2-feb36dbbc8dc
-- title:
--   Grothendieck Bessel: countable moment measure of finite satisfiable
-- statement:
--   If every finite family of moment constraints is satisfiable, then there is one
--   probability measure satisfying all countably many constraints.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L367-L379
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L367-L379

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel

theorem GrothendieckBessel.countable_moment_measure_of_finite_satisfiable
    {J : Type*} [Countable J]
    (h : J → J → ℂ)
    (hfinite : ∀ S : Finset (J × J),
      (⋂ p ∈ S, momentConstraint h p.1 p.2).Nonempty) :
    ∃ μ : ProbabilityMeasure (ClosedComplexUnitDiskProduct J),
      ∀ j k,
        ∫ x, diskMomentBCF j k x ∂(μ : Measure (ClosedComplexUnitDiskProduct J)) =
          h j k := by sorry
