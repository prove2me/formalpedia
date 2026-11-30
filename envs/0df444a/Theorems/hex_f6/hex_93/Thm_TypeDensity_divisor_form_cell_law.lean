-- Prove2me | Theorems.hex_f6.hex_93.Thm_TypeDensity_divisor_form_cell_law
-- name    : TypeDensity.divisor_form_cell_law
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T17:11:50.292343+00:00
-- url     : https://prove2.me/theorems/f693f98b-dc95-4c91-818e-e63b45dcf2a1
-- title:
--   **Divisor cell law.** Assuming the root cell law, the reduced form cell of a divisor `D` with array `m` has law `arrayLaw m`.
-- statement:
--   **Divisor cell law.** Assuming the root cell law, the reduced form cell of a divisor `D` with array `m` has law `arrayLaw m`.
-- source:
--   TypeDensity/Assembly/MonicCells.lean#L1075-L1149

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
import Theorems.hex_68.hex_e9.Thm_TypeDensity_irreducible_cell_type_event
import Theorems.hex_98.hex_df.Thm_TypeDensity_infinity_block_event_law
import Theorems.hex_a1.hex_05.Thm_TypeDensity_array_enumeration
import Theorems.hex_e0.hex_23.Thm_TypeDensity_divisor_vector_properties
import Theorems.hex_5b.hex_a7.Thm_TypeDensity_form_product_type_event_law
import Theorems.hex_1e.hex_a9.Thm_TypeDensity_finite_field_card_primePower
import Theorems.hex_3f.hex_59.Thm_TypeDensity_state_law_coeff_nonneg
import Theorems.hex_f4.hex_8c.Thm_TypeDensity_distinct_monic_irreducible_coprime
import Theorems.hex_0d.hex_06.Thm_TypeDensity_form_cell_monic_identification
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

theorem TypeDensity.divisor_form_cell_law (hroot : RootCellLaw) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [Finite (IsLocalRing.ResidueField O)] [TopologicalSpace O] [IsTopologicalRing O]
    [CompactSpace O] [T2Space O] [SecondCountableTopology O] [MeasurableSpace O] [BorelSpace O]
    (htop : IsAdic (IsLocalRing.maximalIdeal O)) (n : ℕ)
    (D : ExceptionalDivisor (IsLocalRing.ResidueField O))
    (hD : exceptionalDegree (IsLocalRing.ResidueField O) D = n) (m : Pattern n)
    (hm : HasArray (IsLocalRing.ResidueField O) n D m) (σ : FactorType) :
    MeasurableSet (reducedFormCell O n
      (⟨n - D (infinityDirection (IsLocalRing.ResidueField O)),
        Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : Fin (n+1))
      (divisorVector (IsLocalRing.ResidueField O) n D) ∩ insertOne
      (⟨n - D (infinityDirection (IsLocalRing.ResidueField O)),
        Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : Fin (n+1)) ⁻¹'
      affineTypeEvent O n σ) ∧ cellMeasure O n (reducedFormCell O n
      (⟨n - D (infinityDirection (IsLocalRing.ResidueField O)),
        Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : Fin (n+1))
      (divisorVector (IsLocalRing.ResidueField O) n D)) (insertOne
      (⟨n - D (infinityDirection (IsLocalRing.ResidueField O)),
        Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : Fin (n+1)) ⁻¹'
      affineTypeEvent O n σ) = densityValue (lawCoeff (arrayLaw m) σ)
      (Nat.card (IsLocalRing.ResidueField O)) := by sorry
