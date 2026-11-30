-- Prove2me | Theorems.hex_e1.hex_35.Thm_TypeDensity_lawCoef_flatMap
-- name    : TypeDensity.lawCoef_flatMap
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:02:29.659345+00:00
-- url     : https://prove2.me/theorems/e1351667-531c-4797-9d48-6f9af432ebda
-- title:
--   `lawCoef` sends `flatMap` to the sum of the pieces.
-- statement:
--   `lawCoef` sends `flatMap` to the sum of the pieces.
-- source:
--   TypeDensity/Reciprocity/Plethysm.lean#L781-L784

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Theorems.hex_7d.hex_86.Thm_TypeDensity_lawInterp_flatMap
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Log
set_option autoImplicit false

open TypeDensity

theorem TypeDensity.lawCoef_flatMap {α : Type} (xs : List α) (g : α → Law) :
    lawCoef (xs.flatMap g) = (xs.map fun u ↦ lawCoef (g u)).sum := by sorry
