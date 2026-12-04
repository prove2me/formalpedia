-- Prove2me | Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
-- name    : RectangleTilingsPhasedStationaryEnclosure
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:48:07.777371+00:00
-- url     : https://prove2.me/theorems/eaded6d9-52d4-551e-bb23-9e8dc20ea83a
-- title:
--   RectangleTilingsPhasedStationaryEnclosure

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A common coarse endpoint phase for native geometry and stationary rods. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- Round both literal ends outward onto a prescribed phase. Physical
wall contacts remain literal even when the chosen phase misses that wall. -/
theorem exists_phaseControlledEnclosure (B R : HalfOpenLatticeBox 3)
    (phase : Site 3) (C fat : ℕ) (hC : 0 < C) (hFat : fat ≤ C)
    (hNest : R.IsNestedIn B) (hPos : ∀ j, R.lower j < R.upper j)
    (hLower : ∀ j, R.lower j = B.lower j ∨ 4 * (C : ℤ) ≤ R.lower j - B.lower j)
    (hUpper : ∀ j, R.upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - R.upper j) :
    ∃ E : HalfOpenLatticeBox 3,
      R.IsNestedIn E ∧ E.IsNestedIn B ∧
      (∀ j, IsCoarseAtlasCut B phase C fat j (E.lower j) ∧ IsCoarseAtlasCut B phase C fat j (E.upper j)) ∧
      (∀ j, (R.lower j = B.lower j ∧ E.lower j = R.lower j ∨ (C : ℤ) ≤ R.lower j - E.lower j) ∧
        (R.upper j = B.upper j ∧ E.upper j = R.upper j ∨ (C : ℤ) ≤ E.upper j - R.upper j) ∧
        E.upper j - R.upper j ≤ 2 * (C : ℤ) ∧ R.lower j - E.lower j ≤ 2 * (C : ℤ)) := by
  let lo (j : Fin 3) := if R.lower j = B.lower j then R.lower j else
    phase j - roundUpMultiple C (phase j - (R.lower j - (C : ℤ)))
  let hi (j : Fin 3) := if R.upper j = B.upper j then R.upper j else
    phase j + roundUpMultiple C (R.upper j + (C : ℤ) - phase j)
  let E : HalfOpenLatticeBox 3 := ⟨lo, hi⟩
  have hC' : (0 : ℤ) < C := Int.natCast_pos.mpr hC
  have hf : (fat : ℤ) ≤ C := Int.ofNat_le.mpr hFat
  have hLo (j : Fin 3) :
      B.lower j ≤ lo j ∧ lo j ≤ R.lower j ∧ R.lower j - lo j ≤ 2 * (C : ℤ) ∧
      (R.lower j = B.lower j ∧ lo j = R.lower j ∨ (C : ℤ) ≤ R.lower j - lo j) ∧
      IsCoarseAtlasCut B phase C fat j (lo j) := by
    by_cases h : R.lower j = B.lower j
    · rw [show lo j = R.lower j from if_pos h]
      exact ⟨h.ge, le_rfl, by omega, Or.inl ⟨h, rfl⟩, Or.inl h⟩
    · rw [show lo j = phase j - roundUpMultiple C (phase j - (R.lower j - (C : ℤ))) from if_neg h]
      obtain ⟨hm, hl, hu⟩ := roundUpMultiple_spec hC (phase j - (R.lower j - (C : ℤ)))
      have hh := (hLower j).resolve_left h
      have hRaw := hNest j
      refine ⟨by omega, by omega, by omega, Or.inr (by omega), Or.inr (Or.inr ⟨?_, by omega, by omega⟩)⟩
      apply Int.modEq_iff_dvd.mpr
      simpa only [sub_sub_cancel] using hm
  have hHi (j : Fin 3) :
      hi j ≤ B.upper j ∧ R.upper j ≤ hi j ∧ hi j - R.upper j ≤ 2 * (C : ℤ) ∧
      (R.upper j = B.upper j ∧ hi j = R.upper j ∨ (C : ℤ) ≤ hi j - R.upper j) ∧
      IsCoarseAtlasCut B phase C fat j (hi j) := by
    by_cases h : R.upper j = B.upper j
    · rw [show hi j = R.upper j from if_pos h]
      exact ⟨h.le, le_rfl, by omega, Or.inl ⟨h, rfl⟩, Or.inr (Or.inl h)⟩
    · rw [show hi j = phase j + roundUpMultiple C (R.upper j + (C : ℤ) - phase j) from if_neg h]
      obtain ⟨hm, hl, hu⟩ := roundUpMultiple_spec hC (R.upper j + (C : ℤ) - phase j)
      have hh := (hUpper j).resolve_left h
      have hRaw := hNest j
      refine ⟨by omega, by omega, by omega, Or.inr (by omega), Or.inr (Or.inr ⟨?_, by omega, by omega⟩)⟩
      apply Int.modEq_iff_dvd.mpr
      rw [show phase j - (phase j + roundUpMultiple C (R.upper j + (C : ℤ) - phase j)) =
        -roundUpMultiple C (R.upper j + (C : ℤ) - phase j) by ring]
      exact dvd_neg.mpr hm
  exact ⟨E, fun j => ⟨(hLo j).2.1, (hPos j).le, (hHi j).2.1⟩,
    fun j => ⟨(hLo j).1, (hLo j).2.1.trans ((hPos j).le.trans (hHi j).2.1), (hHi j).1⟩,
    fun j => ⟨(hLo j).2.2.2.2, (hHi j).2.2.2.2⟩,
    fun j => ⟨(hLo j).2.2.2.1, (hHi j).2.2.2.1, (hHi j).2.2.1, (hLo j).2.2.1⟩⟩

end ContinuousRectangleTilings


