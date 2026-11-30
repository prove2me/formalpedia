-- Prove2me | Theorems.hex_ec.hex_67.Thm_GrothendieckBessel_pairCoordinateFinset_nonempty_of_nonempty
-- name    : GrothendieckBessel.pairCoordinateFinset_nonempty_of_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:40:41.367465+00:00
-- url     : https://prove2.me/theorems/ec672111-f7ef-50f4-9d04-be05310e1bf2
-- title:
--   Grothendieck Bessel: pair Coordinate Finset nonempty of nonempty
-- statement:
--   The Grothendieck Bessel construction uses the pair Coordinate Finset nonempty of nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L166-L171
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L166-L171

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

theorem GrothendieckBessel.pairCoordinateFinset_nonempty_of_nonempty
    {J : Type*} [DecidableEq J] {S : Finset (J × J)}
    (hS : S.Nonempty) :
    (pairCoordinateFinset S).Nonempty := by sorry
