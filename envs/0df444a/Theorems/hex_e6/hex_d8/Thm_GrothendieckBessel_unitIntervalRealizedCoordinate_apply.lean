-- Prove2me | Theorems.hex_e6.hex_d8.Thm_GrothendieckBessel_unitIntervalRealizedCoordinate_apply
-- name    : GrothendieckBessel.unitIntervalRealizedCoordinate_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:26:54.989255+00:00
-- url     : https://prove2.me/theorems/e6d8db2c-c676-5663-ac27-5db2d8b6c26a
-- title:
--   Grothendieck Bessel: unit Interval Realized Coordinate apply
-- statement:
--   The Grothendieck Bessel construction uses the unit Interval Realized Coordinate apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/UnitIntervalRealization.lean#L34-L39
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/UnitIntervalRealization.lean#L34-L39

import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Mathlib.Probability.Kernel.Representation
import Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization
set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal unitInterval
open GrothendieckBessel

theorem GrothendieckBessel.unitIntervalRealizedCoordinate_apply
    {J : Type*} [Countable J]
    (g : I → ClosedComplexUnitDiskProduct J) (j : J) (x : I) :
    unitIntervalRealizedCoordinate g j (x : ℝ) =
      ((g x j : ClosedComplexUnitDisk) : ℂ) := by sorry
