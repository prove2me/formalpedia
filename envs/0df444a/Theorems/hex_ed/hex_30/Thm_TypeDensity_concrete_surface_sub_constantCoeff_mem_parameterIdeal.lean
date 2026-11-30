-- Prove2me | Theorems.hex_ed.hex_30.Thm_TypeDensity_concrete_surface_sub_constantCoeff_mem_parameterIdeal
-- name    : TypeDensity.concrete_surface_sub_constantCoeff_mem_parameterIdeal
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T13:32:07.199494+00:00
-- url     : https://prove2.me/theorems/ed30b961-9f6e-4398-b836-9405751b3dcf
-- title:
--   In the concrete surface, the image of `s` minus its constant coefficient lies in the parameter ideal `(t, x)`.
-- statement:
--   In the concrete surface, the image of `s` minus its constant coefficient lies in the parameter ideal `(t, x)`.
-- source:
--   TypeDensity/Surfaces/PowerSeries.lean#L661-L685

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_d9.hex_50.Def_TypeDensity_Measure_AdicCylinders
import Definitions.hex_e0.hex_33.Def_TypeDensity_Measure_HenselProducts
import Definitions.hex_2e.hex_89.Def_TypeDensity_Surfaces_Lengths
import Definitions.hex_99.hex_37.Def_TypeDensity_Surfaces_PowerSeries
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
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PicardGroup
set_option autoImplicit false

open TypeDensity

theorem TypeDensity.concrete_surface_sub_constantCoeff_mem_parameterIdeal (O : Type) [CommRing O] (pi : O)
    (u : (TwoSeries O)ˣ) (a b : ℕ) (s : TwoSeries O) :
    surfaceMk O pi u a b s -
    algebraMap O (ConcreteSurface O pi u a b) (MvPowerSeries.constantCoeff s) ∈
    surfaceParameterIdeal O pi u a b := by sorry
