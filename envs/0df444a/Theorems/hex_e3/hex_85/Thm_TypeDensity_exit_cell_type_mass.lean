-- Prove2me | Theorems.hex_e3.hex_85.Thm_TypeDensity_exit_cell_type_mass
-- name    : TypeDensity.exit_cell_type_mass
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:53:02.229744+00:00
-- url     : https://prove2.me/theorems/e385c2f8-95cd-4cb5-b939-b81ec7d7b3fe
-- title:
--   Mass of the type-`σ` box of a non-self (exit) cell: the divisor probability of the cell times the `σ`-coefficient of the product of the descended children laws, times the volume of the state set.
-- statement:
--   The mass of the type-`σ` box of a non-self (exit) cell is the divisor probability of the cell times the `σ`-coefficient of the product of the descended children laws, times the volume of the state set.
-- source:
--   TypeDensity/Recursion/Events.lean#L200-L259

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
import Definitions.hex_5a.hex_8d.Def_TypeDensity_Recursion_ChildMembers
import Theorems.hex_72.hex_1a.Thm_TypeDensity_children_residue_degree_pos
import Theorems.hex_04.hex_62.Thm_TypeDensity_density_value_arith
import Theorems.hex_d4.hex_50.Thm_TypeDensity_law_coeff_prod_formula
import Theorems.hex_cd.hex_28.Thm_TypeDensity_nonself_child_rank_lt
import Theorems.hex_d5.hex_43.Thm_TypeDensity_divisor_probability_pos
import Theorems.hex_f5.hex_95.Thm_TypeDensity_child_volume_ratio
import Theorems.hex_c4.hex_a7.Thm_TypeDensity_terminates_type_unique
import Theorems.hex_1b.hex_2b.Thm_TypeDensity_universe_basic_facts
import Theorems.hex_e7.hex_50.Thm_TypeDensity_lawCoeff_lawProd_descend_eval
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
open scoped BigOperators ENNReal TensorProduct

theorem TypeDensity.exit_cell_type_mass (U : SurfaceUniverse) (i : U.ι) (hnt : (U.M i).s.terminal = false)
    (hIH : ∀ i' : U.ι, (U.M i').s.rank < (U.M i).s.rank → U.LawStatement i') (c : U.exitCells i)
    (σ : FactorType) :
    (U.M i).μ (U.typeBox i c.1 σ) =
      densityValue (.mul (divisorProbability (U.M i).s ((U.M i).cellDegree c.1))
        (lawCoeff (lawProd (((U.M i).childList c.1).map fun z ↦ lawDescend z.1 (stateLaw z.2))) σ))
        (U.M i).q * (U.M i).μ (U.M i).stateSet := by sorry
