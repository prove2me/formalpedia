-- Prove2me | Theorems.hex_ec.hex_f8.Thm_TypeDensity_crossingQ_symm
-- name    : TypeDensity.crossingQ_symm
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:31:36.145822+00:00
-- url     : https://prove2.me/theorems/ecf84afb-4f41-4c6e-b150-19a78899432a
-- title:
--   The symmetry `U_{a,b}(c,h) = U_{b,a}(h,c)`.
-- statement:
--   The symmetry `U_{a,b}(c,h) = U_{b,a}(h,c)` holds.
-- source:
--   TypeDensity/Reciprocity/Patterns.lean#L605-L615

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Theorems.hex_a9.hex_1b.Thm_TypeDensity_lawCoef_stateLaw_crossing_comm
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

theorem TypeDensity.crossingQ_symm (a b c h : ℕ) (ha : 0 < a) (hb : 0 < b) :
    crossingQ a b c h = crossingQ b a h c := by sorry
