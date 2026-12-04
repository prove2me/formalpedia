-- Prove2me | Definitions.hex_82.hex_c8.Def_RectangleTilingsThickAuxiliaryPalette
-- name    : RectangleTilingsThickAuxiliaryPalette
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:32:54.851793+00:00
-- url     : https://prove2.me/theorems/82c8593c-700f-5db9-996b-4b9300dfd9b7
-- title:
--   RectangleTilingsThickAuxiliaryPalette

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
import Definitions.hex_b8.hex_f8.Def_RectangleTilingsRunCompression
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Auxiliary palettes with a large minimum on every side. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- Two successive multiples of the normal period permit every
auxiliary primitive to have a large minimum on every side. -/
def thickAuxiliaryPalette (M c d : ℕ+) (a : ℕ+) : Finset (Box 3) :=
  auxiliaryBarPalette (M * a) c d ∪ auxiliaryBarPalette (M * ⟨(a : ℕ) + 1, by positivity⟩) c d

theorem thickAuxiliaryPalette_twoAxisCondition (M c d a : ℕ+) (hcd : Nat.Coprime c d) :
    TwoAxisCondition (thickAuxiliaryPalette M c d a) := by
  intro i j hn p q hp hq
  obtain ⟨R, hR, hr, hs⟩ := auxiliaryBarPalette_twoAxisCondition (M * a) c d hcd i j hn p q hp hq
  exact ⟨R, Finset.mem_union_left _ hR, hr, hs⟩

theorem thickAuxiliaryPalette_shape (M c d a : ℕ+) {R : Box 3}
    (hR : R ∈ thickAuxiliaryPalette M c d a) :
    ∃ normal : Fin 3, (M : ℕ) ∣ (R normal : ℕ) ∧ (M : ℕ) * (a : ℕ) ≤ (R normal : ℕ) ∧
      ∀ j ≠ normal, R j = c ∨ R j = d := by
  rcases Finset.mem_union.mp hR with h | h
  · obtain ⟨i, hi, ht⟩ := auxiliaryBarPalette_shape h
    refine ⟨i, ?_, ?_, ht⟩
    · rw [hi]
      exact dvd_mul_right _ _
    · rw [hi]
      rfl
  · obtain ⟨i, hi, ht⟩ := auxiliaryBarPalette_shape h
    refine ⟨i, ?_, ?_, ht⟩
    · rw [hi]
      exact dvd_mul_right _ _
    · rw [hi]
      change (M : ℕ) * (a : ℕ) ≤ (M : ℕ) * ((a : ℕ) + 1)
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem periodFactor_zero_of_le {Q : Finset (Box 3)} (N : ℕ+) (j : Fin 3)
    (h : rectangleChargeIdeal (periodPalette N) ≤ rectangleChargeIdeal Q) :
    geometricFactor (chargeCoordinate Q j : RectangleChargeRing Q) (N : ℕ) = 0 := by
  have hR : axisBar j N ∈ periodPalette N := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hIn : rectangleLaurentPolynomial (d := 3) (fun i => (axisBar j N i : ℕ)) ∈
      rectangleChargeIdeal (periodPalette N) :=
    Ideal.subset_span ⟨axisBar j N, hR, rfl⟩
  have hz := (Ideal.Quotient.eq_zero_iff_mem).mpr (h hIn)
  change rectangleCharge Q (fun i => (axisBar j N i : ℕ)) = 0 at hz
  rw [rectangleCharge_eq_prod, Fin.prod_univ_succAbove _ j, axisBar_same] at hz
  simpa [axisBar_other, Fin.succAbove_ne, geometricFactor] using hz

theorem thickAuxiliaryPalette_chargeIdeal (M c d a : ℕ+) (hcd : Nat.Coprime c d) :
    rectangleChargeIdeal (thickAuxiliaryPalette M c d a) = rectangleChargeIdeal (periodPalette M) := by
  let Q := thickAuxiliaryPalette M c d a
  let next : ℕ+ := ⟨(a : ℕ) + 1, by positivity⟩
  have hBig (j : Fin 3) :
      geometricFactor (chargeCoordinate Q j : RectangleChargeRing Q) ((M : ℕ) * (a : ℕ)) = 0 := by
    apply periodFactor_zero_of_le (M * a)
    rw [← auxiliaryBarPalette_chargeIdeal (M * a) c d hcd]
    apply Ideal.span_mono
    rintro _ ⟨R, hR, rfl⟩
    exact ⟨R, Finset.mem_union_left _ hR, rfl⟩
  have hNext (j : Fin 3) :
      geometricFactor (chargeCoordinate Q j : RectangleChargeRing Q) ((M : ℕ) * ((a : ℕ) + 1)) = 0 := by
    apply periodFactor_zero_of_le (M * next)
    rw [← auxiliaryBarPalette_chargeIdeal (M * next) c d hcd]
    apply Ideal.span_mono
    rintro _ ⟨R, hR, rfl⟩
    exact ⟨R, Finset.mem_union_right _ hR, rfl⟩
  have hM (j : Fin 3) : geometricFactor (chargeCoordinate Q j : RectangleChargeRing Q) (M : ℕ) = 0 := by
    have h := hNext j
    rw [Nat.mul_succ, geometricFactor_add, hBig j, zero_add] at h
    let u : (RectangleChargeRing Q)ˣ := chargeCoordinate Q j ^ ((M : ℕ) * (a : ℕ))
    have hu : (↑u : RectangleChargeRing Q) * geometricFactor (chargeCoordinate Q j : RectangleChargeRing Q) (M : ℕ) = 0 := by
      simpa only [u, Units.val_pow_eq_pow_val] using h
    have hh := congrArg (fun z : RectangleChargeRing Q => (↑u⁻¹ : RectangleChargeRing Q) * z) hu
    simpa only [mul_zero, ← mul_assoc, Units.inv_mul, Units.val_one, one_mul] using hh
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro f ⟨R, hR, rfl⟩
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change rectangleCharge (periodPalette M) (fun j => (R j : ℕ)) = 0
    obtain ⟨j, hj, _, _⟩ := thickAuxiliaryPalette_shape M c d a hR
    rw [rectangleCharge_eq_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    obtain ⟨t, ht⟩ := hj
    rw [ht, geometricFactor_mul, geometricFactor_period_eq_zero, zero_mul]
  · apply Ideal.span_le.mpr
    rintro f ⟨R, hR, rfl⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hR
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change rectangleCharge Q (fun k => (axisBar j M k : ℕ)) = 0
    rw [rectangleCharge_eq_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [axisBar_same]
    exact hM j

end ContinuousRectangleTilings


