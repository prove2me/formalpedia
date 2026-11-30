-- Prove2me | Theorems.hex_f4.hex_e5.Thm_TypeDensity_cell_member_index_map
-- name    : TypeDensity.cell_member_index_map
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T16:02:19.07699+00:00
-- url     : https://prove2.me/theorems/f4e5f1cb-e777-4bb8-9742-23b8c6b4af3f
-- title:
--   **The index map of a cell.** For a cell ideal `J` of a concrete member and child quotients `B j ≅ R_j ⧸ Φ J j`, there is an injective `O`-algebra map `R ⧸ J → ∏ B j` with cokernel of length `d(d-1)/2`
-- statement:
--   **The index map of a cell.** For a cell ideal `J` of a concrete member and child quotients `B j ≅ R_j ⧸ Φ J j`, there is an injective `O`-algebra map `R ⧸ J → ∏ B j` with cokernel of length `d(d-1)/2` (`d` the cell degree), compatible with the child maps `α j`.
-- source:
--   TypeDensity/Recursion/RootCellLaw.lean#L722-L811

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_a3.hex_f0.Def_TypeDensity_Blowup_Directions
import Definitions.hex_d9.hex_50.Def_TypeDensity_Measure_AdicCylinders
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_e0.hex_33.Def_TypeDensity_Measure_HenselProducts
import Definitions.hex_2e.hex_89.Def_TypeDensity_Surfaces_Lengths
import Definitions.hex_99.hex_37.Def_TypeDensity_Surfaces_PowerSeries
import Definitions.hex_7d.hex_86.Def_TypeDensity_Formula_FiniteFieldCounts
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_5f.hex_81.Def_TypeDensity_Formula_PatternCounts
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
import Definitions.hex_f9.hex_e7.Def_TypeDensity_Recursion_Termination
import Definitions.hex_bb.hex_a6.Def_TypeDensity_Recursion_OrderDefect
import Definitions.hex_55.hex_6a.Def_TypeDensity_Assembly_NullBridges
import Definitions.hex_53.hex_76.Def_TypeDensity_Assembly_TypeEvents
import Definitions.hex_cd.hex_b5.Def_TypeDensity_Assembly_MonicCells
import Definitions.hex_81.hex_a9.Def_TypeDensity_Blowup_DivisorPoints
import Definitions.hex_4b.hex_0e.Def_TypeDensity_Measure_MemberBoxes
import Definitions.hex_5a.hex_8d.Def_TypeDensity_Recursion_ChildMembers
import Definitions.hex_25.hex_58.Def_TypeDensity_Recursion_RootCellLaw
import Theorems.hex_54.hex_8b.Thm_TypeDensity_parent_ideal_unique_of_level_lattice
import Theorems.hex_38.hex_16.Thm_TypeDensity_two_chart_left_points_maximal
import Theorems.hex_af.hex_c2.Thm_TypeDensity_two_chart_common_multiplicity_eq
import Theorems.hex_45.hex_06.Thm_TypeDensity_fixed_tangent_cell_curve_datum
import Theorems.hex_0f.hex_20.Thm_TypeDensity_chart_point_eq_directionPoint
import Theorems.hex_75.hex_3b.Thm_TypeDensity_concrete_two_chart_glued_generators_exist
import Theorems.hex_27.hex_39.Thm_TypeDensity_has_tangent_divisor_multiplicity
import Theorems.hex_b9.hex_28.Thm_TypeDensity_actual_blowup_restriction_exists
import Theorems.hex_fd.hex_94.Thm_TypeDensity_concrete_infinity_strict_transform_multiplicity
import Theorems.hex_56.hex_e2.Thm_TypeDensity_concrete_strict_transform_multiplicity
import Theorems.hex_e7.hex_70.Thm_TypeDensity_strict_transforms_give_level_lattice_membership
import Theorems.hex_01.hex_16.Thm_TypeDensity_two_chart_right_points_maximal
import Theorems.hex_24.hex_6b.Thm_TypeDensity_two_chart_left_generators_regular_on_overlap
import Theorems.hex_01.hex_cb.Thm_TypeDensity_cell_datum_point_equiv
import Theorems.hex_dd.hex_56.Thm_TypeDensity_cell_child_Phi_eq_map
import Theorems.hex_fc.hex_7a.Thm_TypeDensity_concrete_index_map_reindexed
import Theorems.hex_23.hex_65.Thm_TypeDensity_two_chart_datum_concrete_instances
import Theorems.hex_75.hex_6e.Thm_TypeDensity_concrete_surface_isNoetherianRing
import Theorems.hex_be.hex_96.Thm_TypeDensity_concrete_surface_parameterIdeal_isMaximal
import Theorems.hex_be.hex_2e.Thm_TypeDensity_concrete_surface_maximalIdeal_eq
import Theorems.hex_e1.hex_b3.Thm_TypeDensity_blowupChart_concrete_isNoetherianRing
import Theorems.hex_5d.hex_dd.Thm_TypeDensity_concrete_surface_regular_pair_tx
import Theorems.hex_15.hex_45.Thm_TypeDensity_concrete_surface_regular_pair_xt
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.RegularLocalRing.Defs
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
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
set_option autoImplicit false

open TypeDensity
open scoped BigOperators ENNReal

theorem TypeDensity.cell_member_index_map (m : ConcreteMember) (c : m.cellIndex) (D : CellChildData m c)
    (J : Ideal m.R) (hJ : J ∈ m.toMeasured.cell c) (B : m.toMeasured.childIdx c → Type)
    [∀ j, CommRing (B j)] [∀ j, Algebra m.O (B j)] (eB : ∀ j, B j ≃+* (D.mc j).R ⧸ D.Φ J j)
    (hB : ∀ (j : m.toMeasured.childIdx c) (r : m.O), eB j (algebraMap m.O (B j) r) =
    Ideal.Quotient.mk (D.Φ J j) (algebraMap m.O (D.mc j).R r)) :
    ∃ ψ : (m.R ⧸ J) →ₐ[m.O] ∀ j, B j, Function.Injective ψ ∧ Module.length m.O
        ((∀ j, B j) ⧸ LinearMap.range ψ.toLinearMap) = (chooseTwo (m.toMeasured.cellDegree c) : ℕ∞)
        ∧ ∀ (r : m.R) (j : m.toMeasured.childIdx c), eB j (ψ (Ideal.Quotient.mk J r) j) =
        Ideal.Quotient.mk (D.Φ J j) (D.alpha j r) := by sorry
