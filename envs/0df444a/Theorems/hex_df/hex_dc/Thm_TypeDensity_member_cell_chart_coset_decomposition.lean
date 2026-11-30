-- Prove2me | Theorems.hex_df.hex_dc.Thm_TypeDensity_member_cell_chart_coset_decomposition
-- name    : TypeDensity.member_cell_chart_coset_decomposition
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:38:27.849781+00:00
-- url     : https://prove2.me/theorems/dfdcb866-eb6f-4772-bcb8-539e3408a868
-- title:
--   Coordinate cosets of level `M ≥ cellDegree` give a finite measurable partition of the coordinate space, and the preimage of a cell in any chart is the union of the cosets whose representatives lie in
-- statement:
--   Coordinate cosets of level `M ≥ cellDegree` give a finite measurable partition of the coordinate space, and the preimage of a cell in any chart is the union of the cosets whose representatives lie in the cell.
-- source:
--   TypeDensity/Measure/MemberCharts.lean#L300-L350

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_d9.hex_50.Def_TypeDensity_Measure_AdicCylinders
import Definitions.hex_e0.hex_33.Def_TypeDensity_Measure_HenselProducts
import Definitions.hex_2e.hex_89.Def_TypeDensity_Surfaces_Lengths
import Definitions.hex_99.hex_37.Def_TypeDensity_Surfaces_PowerSeries
import Definitions.hex_7d.hex_86.Def_TypeDensity_Formula_FiniteFieldCounts
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_a3.hex_f0.Def_TypeDensity_Blowup_Directions
import Definitions.hex_ec.hex_da.Def_TypeDensity_Unramified_Extension
import Definitions.hex_a1.hex_80.Def_TypeDensity_Blowup_Charts
import Definitions.hex_5e.hex_4b.Def_TypeDensity_Algebra_AlgebraType
import Definitions.hex_f2.hex_48.Def_TypeDensity_Measure_PrimitiveLocus
import Definitions.hex_c1.hex_69.Def_TypeDensity_Algebra_FactorInvariant
import Definitions.hex_e3.hex_d6.Def_TypeDensity_Surfaces_TruncatedSeries
import Definitions.hex_bf.hex_cd.Def_TypeDensity_Blowup_TwoChartCurveData
import Definitions.hex_f1.hex_8e.Def_TypeDensity_Surfaces_ConcreteAtlas
import Definitions.hex_aa.hex_70.Def_TypeDensity_Recursion_Members
import Definitions.hex_00.hex_f2.Def_TypeDensity_Measure_MemberCharts
import Theorems.hex_20.hex_8a.Thm_TypeDensity_coordinate_coset_representatives_exist
import Theorems.hex_d9.hex_67.Thm_TypeDensity_surface_state_vertical_perturbation
import Theorems.hex_fe.hex_a9.Thm_TypeDensity_fixed_tangent_cell_chart_partition
import Theorems.hex_73.hex_75.Thm_TypeDensity_coordinateLift_smul_eq_mul
import Theorems.hex_9b.hex_7c.Thm_TypeDensity_finite_coordinate_borel_cylinders
import Theorems.hex_a4.hex_9b.Thm_TypeDensity_concrete_member_charts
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
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.Algebra.Group.NatPowAssoc
set_option autoImplicit false

open TypeDensity
open scoped BigOperators ENNReal
open scoped Classical

theorem TypeDensity.member_cell_chart_coset_decomposition (m : ConcreteMember) (c : m.toMeasured.cellIndex)
    (Mlev : ℕ) (hM : m.toMeasured.cellDegree c ≤ Mlev) :
    ∃ reps : Finset (Fin m.s.degree → m.O),
      (∀ z : Fin m.s.degree → m.O, ∃! z₀, z₀ ∈ reps ∧ adicCongr (Ideal.span {m.S.pi}) Mlev z z₀) ∧
      (∀ z₀ : Fin m.s.degree → m.O, MeasurableSet (coordinateCoset m.S.pi Mlev z₀)) ∧
      (reps : Set (Fin m.s.degree → m.O)).PairwiseDisjoint
      (fun z₀ => coordinateCoset m.S.pi Mlev z₀) ∧ ∀ i : m.atlas.ι,
        coordinateIdeal m.S.pi (m.atlas.chart i).f (m.atlas.chart i).b ⁻¹' m.toMeasured.cell c =
        ⋃ z₀ ∈ reps.filter
        (fun z₀ => coordinateIdeal m.S.pi (m.atlas.chart i).f (m.atlas.chart i).b z₀ ∈
        m.toMeasured.cell c), coordinateCoset m.S.pi Mlev z₀ := by sorry
